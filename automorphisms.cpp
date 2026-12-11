// template_automorphisms.cpp
//
// Computes Aut(T) from template T (from Gill & Wanless, "Pairs of MOLS of order ten satisfying non-trivial relations" (2022), Section 3)
//
// A template of order n=10 and type (lambda0,lambda1,lambda2,...,lambda_{k-1}) consists of:
//   - a set of "relational" rows, by convention rows 0..lambda0-1
//   - a set of "relational" columns, by convention columns 0..lambda1-1
//   - NUM_SQ binary frequency squares F0..F{NUM_SQ-1} (10x10 arrays of 0/1), where Ft has (10-lambda) zeros and lambda ones in every row and every column.
//     This file is set up for type 4^2 2^3: NUM_SQ = 3 (change NUM_SQ for other types, e.g. 2 for 4^4).
//
// Two templates of the same type are isomorphic (paper, Section 3) if one can be obtained from the other by:
//   1. permuting rows, mapping relational rows to relational rows,
//   2. permuting columns, mapping relational columns to relational columns,
//   3. transposing everything (rows <-> columns),
//   4. reordering the frequency squares (squares may only be exchanged with squares of the same lambda; for 4^2 2^3 all three have lambda = 2, so any of
//      the 3! = 6 orderings is allowed).
// Aut(T) is the group of such operations that map T to itself.
//
// This file builds a colored graph whose automorphism group is exactly Aut(T) as defined above, runs nauty on it, and decodes every reported generator into:
//      a row permutation, a column permutation, whether rows/columns were transposed, and the permutation applied to the frequency squares.
// Every decoded element is also checked directly against the template (not just against the graph).
//
// The template can be given either way:
//
//   * a text file: NUM_SQ blocks of 10 lines of 10 characters ('0'/'1'), blocks separated by optional blank lines (F0, then F1, then F2)
//
//   * a record index into the packed binary template file (a first argument made only of digits). Record layout (as written by 44222_templates.cpp):
//     NUM_SQ * 100 bits packed LSB-first, F0 then F1 then F2, each row-major, padded to whole bytes (3 * 100 = 300 bits -> 38 bytes per record)
//
// lambda_row / lambda_col default to 4 (type 4^2 2^3 and 4^4 both have 4 relational rows and columns); override them if your template differs.

#include <array>
#include <vector>
#include <string>
#include <iostream>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <unordered_set>

#include "nauty.h"
#include "nausparse.h"

using namespace std;

// -----------------------------------------------------------------------
// Vertex layout
// -----------------------------------------------------------------------
constexpr int NUM_SQ = 3;                // frequency squares in the template (3 for 4^2 2^3)

constexpr int ROW_HUB = 0;
constexpr int COL_HUB = 1;
constexpr int F_HUB_BASE = 2;                           // hubs of F0..F{NUM_SQ-1}: 2 .. 4

constexpr int ROW_BASE  = F_HUB_BASE + NUM_SQ;          // rows:      5 .. 14
constexpr int COL_BASE  = ROW_BASE + 10;                // cols:     15 .. 24
constexpr int SYM_BASE  = COL_BASE + 10;                // symbols:  25 .. 30  (square s, value v -> SYM_BASE + 2*s + v)
constexpr int CELL_BASE = SYM_BASE + 2 * NUM_SQ;        // cells:    31 .. 130

constexpr int N_NAUTY = CELL_BASE + 100;                // = 131

static inline int cell_vertex(int i, int j)    { return CELL_BASE + i * 10 + j; }
static inline int symbol_vertex(int sq, int v) { return SYM_BASE + 2 * sq + v; }
static inline int hub_vertex(int sq)           { return F_HUB_BASE + sq; }

using Template = int[NUM_SQ][10][10];

// -----------------------------------------------------------------------
// Reading the template file
// -----------------------------------------------------------------------
static bool read_bits_block(ifstream& in, int arr[10][10]) {
	int row = 0;
	string line;
	while (row < 10 && getline(in, line)) {
		// strip whitespace/CR
		string s;
		for (char c : line) if (c == '0' || c == '1') s.push_back(c);
		if (s.empty()) continue; // skip blank lines
		if ((int)s.size() != 10) {
			cerr << "Malformed line (expected 10 bits, got " << s.size() << "): " << line << "\n";
			return false;
		}
		for (int j = 0; j < 10; ++j) arr[row][j] = s[j] - '0';
		++row;
	}
	return row == 10;
}

static bool read_template(const string& path, Template F) {
	ifstream in(path);
	if (!in) { cerr << "Cannot open template file: " << path << "\n"; return false; }
	for (int sq = 0; sq < NUM_SQ; ++sq)
		if (!read_bits_block(in, F[sq])) {
			cerr << "Failed to read F" << sq << " block (need 10 lines of 10 bits)\n";
			return false;
		}
	return true;
}

// Default location of the packed binary template file when none is given on the command line
#ifndef DEFAULT_TEMPLATE_BIN
#define DEFAULT_TEMPLATE_BIN "templates.bin"
#endif

// -----------------------------------------------------------------------
// Reading the template from the packed binary file
// -----------------------------------------------------------------------
static bool read_template_binary(const string& binary_path, int template_id, Template F) {
	if (template_id < 0) {
		cerr << "Invalid template ID: " << template_id << "\n";
		return false;
	}

	ifstream in(binary_path, ios::binary);
	if (!in) { cerr << "Cannot open binary template file: " << binary_path << "\n"; return false; }

	constexpr int bits_per_template = NUM_SQ * 10 * 10;
	constexpr streamoff block_size = (bits_per_template + 7) / 8;   // 38 bytes for 3 squares (was 25 for 2)
	in.seekg((streamoff)template_id * block_size);
	if (!in) { cerr << "Invalid template ID or seek error (id=" << template_id << ")\n"; return false; }

	unsigned char buffer[block_size];
	in.read(reinterpret_cast<char*>(buffer), block_size);
	if (in.gcount() != block_size) {
		cerr << "Could not read a full template block for id " << template_id << " from " << binary_path
			 << " (got " << in.gcount() << " of " << block_size << " bytes)\n";
		return false;
	}

	int bit_index = 0;
	for (int sq = 0; sq < NUM_SQ; ++sq)
		for (int i = 0; i < 10; ++i)
			for (int j = 0; j < 10; ++j) {
				F[sq][i][j] = (buffer[bit_index / 8] >> (bit_index % 8)) & 1;
				++bit_index;
			}

	return true;
}

// True when `s` is a nonempty run of digits, i.e. a record index into the binary file rather than a path.
static inline bool is_template_id(const string& s) {
	return !s.empty() && s.find_first_not_of("0123456789") == string::npos;
}

// -----------------------------------------------------------------------
// Validation: each row and column of a frequency square must have a constant number of ones, and that count is the square's lambda.
// -----------------------------------------------------------------------
static bool detect_lambda(const int F[10][10], const char* name, int& lambda_out) {
	int row_ones[10], col_ones[10] = {0};
	for (int i = 0; i < 10; ++i) {
		int c = 0;
		for (int j = 0; j < 10; ++j) { c += F[i][j]; col_ones[j] += F[i][j]; }
		row_ones[i] = c;
	}
	int lambda = row_ones[0];
	for (int i = 0; i < 10; ++i) {
		if (row_ones[i] != lambda) {
			cerr << "Invalid template: " << name << " row " << i << " has " << row_ones[i] << " ones, expected " << lambda << " (rows must be permutations of the same multiset).\n";
			return false;
		}
	}
	for (int j = 0; j < 10; ++j) {
		if (col_ones[j] != lambda) {
			cerr << "Invalid template: " << name << " column " << j << " has " << col_ones[j] << " ones, expected " << lambda << " (columns must be permutations of the same multiset).\n";
			return false;
		}
	}
	lambda_out = lambda;
	return true;
}

// -----------------------------------------------------------------------
// Graph construction
// -----------------------------------------------------------------------
struct BuiltGraph {
	vector<size_t> v;
	vector<int> d;
	vector<int> e;
	sparsegraph sg;
};

static BuiltGraph build_graph(const Template F) {
	vector<vector<int>> adj(N_NAUTY);

	auto add_edge = [&](int a, int b) {
		adj[a].push_back(b);
		adj[b].push_back(a);
	};

	for (int r = 0; r < 10; ++r) add_edge(ROW_HUB, ROW_BASE + r);
	for (int c = 0; c < 10; ++c) add_edge(COL_HUB, COL_BASE + c);
	for (int sq = 0; sq < NUM_SQ; ++sq) {
		add_edge(hub_vertex(sq), symbol_vertex(sq, 0));
		add_edge(hub_vertex(sq), symbol_vertex(sq, 1));
	}

	for (int i = 0; i < 10; ++i) {
		for (int j = 0; j < 10; ++j) {
			int cell = cell_vertex(i, j);
			add_edge(cell, ROW_BASE + i);
			add_edge(cell, COL_BASE + j);
			for (int sq = 0; sq < NUM_SQ; ++sq)
				add_edge(cell, symbol_vertex(sq, F[sq][i][j]));
		}
	}

	BuiltGraph g;
	g.v.resize(N_NAUTY);
	g.d.resize(N_NAUTY);
	size_t off = 0;
	for (int i = 0; i < N_NAUTY; ++i) {
		g.v[i] = off;
		g.d[i] = (int)adj[i].size();
		off += adj[i].size();
	}
	g.e.resize(off);
	for (int i = 0; i < N_NAUTY; ++i)
		copy(adj[i].begin(), adj[i].end(), g.e.begin() + g.v[i]);

	SG_INIT(g.sg);
	g.sg.nv = N_NAUTY;
	g.sg.nde = (int)off;
	g.sg.v = g.v.data();
	g.sg.d = g.d.data();
	g.sg.e = g.e.data();
	g.sg.vlen = N_NAUTY;
	g.sg.dlen = N_NAUTY;
	g.sg.elen = (int)off;
	g.sg.w = nullptr;
	g.sg.wlen = 0;
	return g;
}

// -----------------------------------------------------------------------
// Initial partition: this is what encodes the allowed template isomorphism operations (and rules out anything else).
//
//   {ROW_HUB, COL_HUB}                        -- lets transpose be considered
//   {hubs of all squares with the same lambda}-- lets those squares be reordered (all NUM_SQ hubs together when every lambda is equal, as in 4^2 2^3)
//   relational rows + relational cols         -- row/col perms must preserve this split, and a transpose may exchange them
//   non-relational rows + non-relational cols
//   {value-1 symbol nodes of squares with the same lambda}  -- "relational" symbol value, shared across exchangeable squares
//   {value-0 symbol nodes of squares with the same lambda}
//   all 100 cell nodes                        -- free
//
// Squares with different lambda go into different cells, so they can never be exchanged.
//
// fix_last_square: give the last frequency square (F2) a cell of its own, so that it can never be exchanged with F0 or F1. This is what the 2-MOLS search needs: Q and Z are searched,
// F2 only contributes its two relational lines (Pi4), so an element that moves F2 does not map the search space to itself. The group that remains is the stabilizer of F2.
// -----------------------------------------------------------------------
static void build_partition(int lambda_row, int lambda_col, const array<int, NUM_SQ>& lambdas_in, int lab[N_NAUTY], int ptn[N_NAUTY], bool fix_last_square = false) {
	array<int, NUM_SQ> lambdas = lambdas_in;
	if (fix_last_square) lambdas[NUM_SQ - 1] = -1;   // a real lambda is never negative, so F2 lands in a cell by itself

	int pos = 0;
	auto add_cell = [&](const vector<int>& members) {
		for (size_t k = 0; k < members.size(); ++k) {
			lab[pos] = members[k];
			ptn[pos] = (k + 1 < members.size()) ? 1 : 0;
			++pos;
		}
	};

	add_cell({ROW_HUB, COL_HUB});

	vector<int> distinct(lambdas.begin(), lambdas.end());
	sort(distinct.begin(), distinct.end());
	distinct.erase(unique(distinct.begin(), distinct.end()), distinct.end());

	for (int L : distinct) {
		vector<int> hubs;
		for (int sq = 0; sq < NUM_SQ; ++sq) if (lambdas[sq] == L) hubs.push_back(hub_vertex(sq));
		add_cell(hubs);
	}

	// Relational rows and columns must share a color class so that a transpose can exchange them.
	{
		vector<int> rel;
		for (int r = 0; r < lambda_row; ++r) rel.push_back(ROW_BASE + r);
		for (int c = 0; c < lambda_col; ++c) rel.push_back(COL_BASE + c);
		if (!rel.empty()) add_cell(rel);
	}

	// Likewise for non-relational rows and columns.
	{
		vector<int> nrel;
		for (int r = lambda_row; r < 10; ++r) nrel.push_back(ROW_BASE + r);
		for (int c = lambda_col; c < 10; ++c) nrel.push_back(COL_BASE + c);
		if (!nrel.empty()) add_cell(nrel);
	}

	for (int val = 1; val >= 0; --val)
		for (int L : distinct) {
			vector<int> syms;
			for (int sq = 0; sq < NUM_SQ; ++sq) if (lambdas[sq] == L) syms.push_back(symbol_vertex(sq, val));
			add_cell(syms);
		}

	{
		vector<int> cells; cells.reserve(100);
		for (int p = 0; p < 100; ++p) cells.push_back(CELL_BASE + p);
		add_cell(cells);
	}

	if (pos != N_NAUTY) {
		cerr << "Internal error: partition covers " << pos << " of " << N_NAUTY << " vertices\n";
		exit(1);
	}
}

// -----------------------------------------------------------------------
// Automorphism capture + decoding
// -----------------------------------------------------------------------
static vector<array<int, N_NAUTY>> g_generators;

static void userautomproc(int /*count*/, int* perm, int* /*orbits*/, int /*numorbits*/, int /*stabvertex*/, int n) {
	array<int, N_NAUTY> p;
	for (int i = 0; i < n; ++i) p[i] = perm[i];
	g_generators.push_back(p);
}

struct DecodedTemplateAuto {
	bool transpose;                 // rows <-> columns
	array<int, NUM_SQ> sq_dest;     // frequency square s is sent to square sq_dest[s]
	array<int, 10> row_dest;        // row_dest[i] = destination index within its destination block (rows, or columns if transposed)
	array<int, 10> col_dest;
	array<int, 100> point_perm;     // point_perm[i*10+j] = i'*10+j'
};

static DecodedTemplateAuto decode(const array<int, N_NAUTY>& perm) {
	DecodedTemplateAuto d{};
	d.transpose = (perm[ROW_HUB] == COL_HUB);

	for (int sq = 0; sq < NUM_SQ; ++sq)
		d.sq_dest[sq] = perm[hub_vertex(sq)] - F_HUB_BASE;

	for (int i = 0; i < 10; ++i) {
		int dst = perm[ROW_BASE + i];
		d.row_dest[i] = (dst >= ROW_BASE && dst < ROW_BASE + 10) ? (dst - ROW_BASE) : (dst - COL_BASE);
	}
	for (int j = 0; j < 10; ++j) {
		int dst = perm[COL_BASE + j];
		d.col_dest[j] = (dst >= COL_BASE && dst < COL_BASE + 10) ? (dst - COL_BASE) : (dst - ROW_BASE);
	}
	for (int i = 0; i < 10; ++i)
		for (int j = 0; j < 10; ++j)
			d.point_perm[i * 10 + j] = perm[cell_vertex(i, j)] - CELL_BASE;
	return d;
}

// Independent check, straight from the template (not the graph): the decoded operation must be consistent with itself and must map the template to itself.
static bool decoded_preserves_template(const DecodedTemplateAuto& d, const Template F, int lambda_row, int lambda_col) {
	// relational rows/columns map to relational rows/columns (swapping roles when transposed)
	for (int i = 0; i < 10; ++i)
		if ((i < lambda_row) != (d.row_dest[i] < (d.transpose ? lambda_col : lambda_row))) return false;
	for (int j = 0; j < 10; ++j)
		if ((j < lambda_col) != (d.col_dest[j] < (d.transpose ? lambda_row : lambda_col))) return false;

	for (int i = 0; i < 10; ++i)
		for (int j = 0; j < 10; ++j) {
			int pi = d.transpose ? d.col_dest[j] : d.row_dest[i];   // image row
			int pj = d.transpose ? d.row_dest[i] : d.col_dest[j];   // image column
			if (d.point_perm[i * 10 + j] != pi * 10 + pj) return false;
			for (int sq = 0; sq < NUM_SQ; ++sq)
				if (F[d.sq_dest[sq]][pi][pj] != F[sq][i][j]) return false;
		}
	return true;
}

template <size_t N>
static string perm_to_cycles(const array<int, N>& p) {
	array<bool, N> seen{};
	ostringstream out;
	for (size_t i = 0; i < N; ++i) {
		if (seen[i] || p[i] == (int)i) { seen[i] = true; continue; }
		out << "(";
		int j = (int)i; bool first = true;
		while (!seen[j]) { seen[j] = true; if (!first) out << " "; out << j; first = false; j = p[j]; }
		out << ")";
	}
	string s = out.str();
	return s.empty() ? "()" : s;
}

static void print_automorphism(int idx, const DecodedTemplateAuto& d) {
	cout << "Automorphism #" << idx << "\n";
	cout << "  transpose (row<->col):      " << (d.transpose ? "yes" : "no") << "\n";
	cout << "  square permutation (F0..F" << NUM_SQ - 1 << "): " << perm_to_cycles(d.sq_dest) << "\n";
	cout << "  row permutation" << (d.transpose ? " (rows -> destination columns)" : "") << ": " << perm_to_cycles(d.row_dest) << "\n";
	cout << "  col permutation" << (d.transpose ? " (cols -> destination rows)" : "") << ": " << perm_to_cycles(d.col_dest) << "\n";
	int moved = 0;
	for (int p = 0; p < 100; ++p) if (d.point_perm[p] != p) ++moved;
	cout << "  points moved: " << moved << " / 100\n\n";
}

// -----------------------------------------------------------------------
// Group closure: expand generators nauty found into the full, explicit automorphism group by repeatedly composing known elements with generators.
// Each resulting permutation is independently re-verified against the actual graph adjacency.
// -----------------------------------------------------------------------
using Perm = array<int, N_NAUTY>;

static Perm identity_perm() {
	Perm p;
	for (int i = 0; i < N_NAUTY; ++i) p[i] = i;
	return p;
}

static Perm compose(const Perm& a, const Perm& b) {
	// (a after b): result[x] = a[b[x]]
	Perm r;
	for (int i = 0; i < N_NAUTY; ++i) r[i] = a[b[i]];
	return r;
}

// Independent structural verification: perm must preserve adjacency of the actual built graph.
static bool is_graph_automorphism(const Perm& perm, const BuiltGraph& g) {
	static vector<vector<char>> adj; // memoized adjacency matrix, built once
	if (adj.empty()) {
		adj.assign(N_NAUTY, vector<char>(N_NAUTY, 0));
		for (int u = 0; u < N_NAUTY; ++u) {
			size_t base = g.v[u];
			int deg = g.d[u];
			for (int k = 0; k < deg; ++k) adj[u][g.e[base + k]] = 1;
		}
	}
	for (int u = 0; u < N_NAUTY; ++u) {
		size_t base = g.v[u];
		int deg = g.d[u];
		for (int k = 0; k < deg; ++k) {
			int v = g.e[base + k];
			if (!adj[perm[u]][perm[v]]) return false;
		}
	}
	return true;
}

struct PermHash {
	size_t operator()(const Perm& p) const {
		size_t h = 1469598103934665603ULL;
		for (int x : p) { h ^= (size_t)x; h *= 1099511628211ULL; }
		return h;
	}
};

// Returns the full group as a vector of verified permutations (includes the identity).
static vector<Perm> close_group(const vector<Perm>& generators, const BuiltGraph& g, long long expected_order, size_t hard_cap = 2000000) {
	unordered_set<Perm, PermHash> seen;
	vector<Perm> frontier;
	Perm id = identity_perm();
	seen.insert(id);
	frontier.push_back(id);

	vector<Perm> all;
	all.push_back(id);

	while (!frontier.empty()) {
		vector<Perm> next_frontier;
		for (const Perm& f : frontier) {
			for (const Perm& gen : generators) {
				Perm cand = compose(gen, f);
				if (seen.find(cand) == seen.end()) {
					seen.insert(cand);
					all.push_back(cand);
					next_frontier.push_back(cand);
					if (all.size() > hard_cap) {
						cerr << "Warning: group closure exceeded " << hard_cap << " elements; aborting early. Something is likely wrong (expected order was " << expected_order << ").\n";
						return all;
					}
				}
			}
		}
		frontier.swap(next_frontier);
	}

	// Independently verify every element found.
	for (const Perm& p : all) {
		if (!is_graph_automorphism(p, g)) {
			cerr << "FATAL: an element produced by group closure is NOT a valid graph automorphism. This indicates a bug (likely in compose() or in the generators). Aborting.\n";
			exit(1);
		}
	}

	return all;
}


// -----------------------------------------------------------------------

int main(int argc, char* argv[]) {
	if (argc < 2) {
		cerr << "Usage: " << argv[0] << " <template.txt | TEMPLATE_ID> [lambda_row] [lambda_col] [--bin <templates.bin>] [--fix-last-square]\n"
			 << "  A numeric first argument selects that record of the packed binary template file (default " << DEFAULT_TEMPLATE_BIN << ");\n"
			 << "  anything else is read as a text template (" << NUM_SQ << " blocks of 10x10 bits).\n"
			 << "  lambda_row/lambda_col default to 4 (type 4^2 2^3).\n"
			 << "  --fix-last-square keeps F2 fixed (only Q <-> Z may be exchanged), the group used by the 2-MOLS search.\n";
		return 1;
	}

	string template_arg = argv[1];
	string binary_file  = DEFAULT_TEMPLATE_BIN;
	int lambda_row = 4, lambda_col = 4;
	bool fix_last_square = false;

	// Positional lambdas are kept for compatibility; --bin may appear anywhere after the template argument
	int positional = 0;
	for (int i = 2; i < argc; ++i) {
		string arg = argv[i];
		if (arg == "--fix-last-square") { fix_last_square = true; continue; }
		if (arg == "--bin") {
			if (i + 1 >= argc) { cerr << "Missing value for --bin\n"; return 1; }
			binary_file = argv[++i];
			continue;
		}
		if (positional == 0)      lambda_row = atoi(arg.c_str());
		else if (positional == 1) lambda_col = atoi(arg.c_str());
		else { cerr << "Unrecognized argument: " << arg << "\n"; return 1; }
		++positional;
	}

	Template F;
	if (is_template_id(template_arg)) {
		int template_id = atoi(template_arg.c_str());
		cout << "Template source: " << binary_file << " record " << template_id << "\n";
		if (!read_template_binary(binary_file, template_id, F)) return 1;
	} else {
		cout << "Template source: " << template_arg << "\n";
		if (!read_template(template_arg, F)) return 1;
	}

	array<int, NUM_SQ> lambdas{};
	for (int sq = 0; sq < NUM_SQ; ++sq) {
		string name = "F" + to_string(sq);
		if (!detect_lambda(F[sq], name.c_str(), lambdas[sq])) return 1;
	}

	cout << "Detected type: lambda0(row)=" << lambda_row << ", lambda1(col)=" << lambda_col;
	for (int sq = 0; sq < NUM_SQ; ++sq) cout << ", lambda" << sq + 2 << "(F" << sq << ")=" << lambdas[sq];
	cout << "\n";
	if (*min_element(lambdas.begin(), lambdas.end()) != *max_element(lambdas.begin(), lambdas.end()))
		cout << "Note: the frequency squares do not all have the same lambda, so only squares with equal lambda can be exchanged.\n";
	if (lambda_row != lambda_col)
		cout << "Note: lambda_row != lambda_col, so transpose can never be a valid automorphism.\n";
	cout << "\n";

	BuiltGraph g = build_graph(F);

	int lab[N_NAUTY], ptn[N_NAUTY], orbits[N_NAUTY];
	build_partition(lambda_row, lambda_col, lambdas, lab, ptn, fix_last_square);

	DEFAULTOPTIONS_SPARSEGRAPH(options);
	options.getcanon      = TRUE;
	options.defaultptn    = FALSE;
	options.writeautoms   = FALSE;
	options.writemarkers  = FALSE;
	options.userautomproc = userautomproc;

	statsblk stats;
	sparsegraph canon_sg;
	SG_INIT(canon_sg);

	g_generators.clear();
	sparsenauty(&g.sg, lab, ptn, orbits, &options, &stats, &canon_sg);

	cout << "Automorphism group order: " << stats.grpsize1;
	if (stats.grpsize2 != 0) cout << " * 10^" << stats.grpsize2;
	cout << "\n";
	cout << "Number of generators reported by nauty: " << g_generators.size() << "\n\n";

	cout << "--- Generators as reported by nauty (not yet closed into a full group) ---\n\n";
	for (size_t i = 0; i < g_generators.size(); ++i) {
		DecodedTemplateAuto d = decode(g_generators[i]);
		if (!decoded_preserves_template(d, F, lambda_row, lambda_col)) {
			cerr << "FATAL: generator " << i + 1 << " does not map the template to itself when decoded; the graph/partition or decode() has a bug.\n";
			return 1;
		}
		print_automorphism((int)i + 1, d);
	}

	// ---------------------------------------------------------------
	// Expand to the full, explicit, independently-verified group.
	// ---------------------------------------------------------------
	long long expected_order = (long long)stats.grpsize1; // fine unless grpsize2 != 0 (astronomically large group)
	if (stats.grpsize2 != 0) {
		cout << "Group order has a 10^" << stats.grpsize2 << " factor, too large to enumerate; skipping full closure.\n";
		return 0;
	}

	vector<Perm> gens(g_generators.begin(), g_generators.end());
	vector<Perm> full_group = close_group(gens, g, expected_order);

	cout << "==========================================================\n";
	cout << "Full automorphism group: " << full_group.size() << " elements (nauty reported order " << expected_order << "), "
		 << (full_group.size() == (size_t)expected_order ? "MATCH" : "MISMATCH!") << "\n";
	cout << "Every element below was independently re-verified against the graph adjacency and the template.\n";
	cout << "==========================================================\n\n";

	if (full_group.size() != (size_t)expected_order) {
		cerr << "Warning: closure size does not match nauty's reported group order. Do not trust the listing below.\n";
	}

	for (const Perm& p : full_group)
		if (!decoded_preserves_template(decode(p), F, lambda_row, lambda_col)) {
			cerr << "FATAL: a group element does not map the template to itself when decoded.\n";
			return 1;
		}

	if (full_group.size() <= 200) {
		for (size_t i = 0; i < full_group.size(); ++i)
			print_automorphism((int)i + 1, decode(full_group[i]));
	} else {
		cout << "(" << full_group.size() << " elements verified but not printed individually; raise the threshold in the source if you want the full listing.)\n";
	}

	return 0;
}
