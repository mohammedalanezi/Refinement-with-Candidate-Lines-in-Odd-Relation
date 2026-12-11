// 44222_templates.cpp
//
// Generates the isomorphism classes of templates of ODD type 4^2 2^3 (relation_type = {4,4,2,2,2}), as in Gill & Wanless, "Pairs of MOLS of order ten satisfying
// non-trivial relations", section 3.3. A template is three binary frequency squares F0, F1, F2 (parallel classes 2, 3, 4); rows 0..3 and columns 0..3 are the
// relational rows/columns (parallel classes 0 and 1).
//
// Output file (consumed by read_template_from_binary() in template_to_all_refinements.cpp):
//   one fixed-size block per template, in the order found, each block = 3 * 100 bits = 38 bytes (last byte padded with zeros)
//   bit i of the block (byte i/8, bit i%8, LSB first) is: F0[r][c] for i = 10r + c, then F1[r][c] for i = 100 + 10r + c, then F2[r][c] for i = 200 + 10r + c
//
// Build needs cadical.hpp / exhaustive.hpp (exhaustive-search propagator fork) and nauty.
// Usage: ./44222_templates [output_file]    (default: templates_44222.bin; rename/copy to templates.bin for the refinement program)

#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <unordered_set>
#include <chrono>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <iomanip>
#include <cstdlib>
#include <cstdint>

#include "cadical.hpp"
#include "exhaustive.hpp"
#include "nauty.h"

#define RUN_REFERENCE_CHECK  1    // compare found templates against the 30 templates of the paper's Table 2 (cheap)
#define RUN_REFINEMENT_CHECK 0    // for every template, SAT-search for an actual 3-MOLS(10) refining it (can take up to REFINEMENT_TIMEOUT_S per template)
#define RUN_DEBUG_CHECKS     0    // isomorphism self-test, group sizes, raw constraint verification, unmatched-grid dump

using namespace std;

// ---------------------------------------------------------------------------
// Problem constants
// ---------------------------------------------------------------------------
constexpr int order        = 10;
constexpr int k            = 5;                      // parallel classes: 0 = rows, 1 = cols, 2..4 = the three frequency squares
constexpr int num_real_sq  = k - 2;                  // 3 real frequency squares (classes 2,3,4)
constexpr int symbol_count = 2;                      // binary frequency squares
constexpr int relation_type[k] = {4, 4, 2, 2, 2};    // lambda_i of each parallel class
constexpr double REFINEMENT_TIMEOUT_S = 300.0;

static_assert(relation_type[0] == relation_type[1], "transpose symmetry breaking needs lambda_0 == lambda_1");
static_assert(num_real_sq * order * order == 300, "templates.bin block layout assumes 300 bits");

// ---------------------------------------------------------------------------
// Timeout terminator: lets CaDiCaL unwind solve() cleanly
// ---------------------------------------------------------------------------
struct CubeTimeoutTerminator : public CaDiCaL::Terminator {
	chrono::steady_clock::time_point start;
	double limit_seconds;
	bool   hit = false;

	explicit CubeTimeoutTerminator(double limit_seconds_)
		: start(chrono::steady_clock::now()), limit_seconds(limit_seconds_) {}

	bool terminate() override {
		double elapsed = chrono::duration<double>(chrono::steady_clock::now() - start).count();
		if (elapsed > limit_seconds) {
			hit = true;
			return true;
		}
		return false;
	}
};

// ---------------------------------------------------------------------------
// Fingerprint-based certificate dedup: instead of storing every nauty canonical form (N_NAUTY*M_NAUTY words), store a 128-bit hash of it
// ---------------------------------------------------------------------------
struct Fingerprint128 {
	uint64_t hi = 0, lo = 0;
	bool operator==(const Fingerprint128& o) const { return hi == o.hi && lo == o.lo; }
};

namespace std {
	template <> struct hash<Fingerprint128> {
		size_t operator()(const Fingerprint128& f) const noexcept {
			// f.lo/f.hi are already well-mixed, so a light final mix (splitmix64-style) is enough
			uint64_t x = f.hi ^ (f.lo + 0x9e3779b97f4a7c15ULL + (f.hi << 6) + (f.hi >> 2));
			x ^= x >> 33;
			x *= 0xff51afd7ed558ccdULL;
			x ^= x >> 33;
			return (size_t)x;
		}
	};
}

static inline uint64_t fnv1a64(const void* data, size_t len, uint64_t seed) {
	const unsigned char* p = (const unsigned char*)data;
	uint64_t h = 0xcbf29ce484222325ULL ^ seed;
	for (size_t i = 0; i < len; ++i) {
		h ^= p[i];
		h *= 0x100000001b3ULL;
	}
	return h;
}

static inline Fingerprint128 compute_fingerprint(const setword* canong, int n, int m) {
	size_t len = (size_t)n * (size_t)m * sizeof(setword);
	Fingerprint128 fp;
	fp.lo = fnv1a64(canong, len, 0x9e3779b97f4a7c15ULL);
	fp.hi = fnv1a64(canong, len, 0xc2b2ae3d27d4eb4fULL);
	return fp;
}

// ---------------------------------------------------------------------------
// Grids: grid[sq][r][c] is the value (0/1) of real frequency square sq (sq = 0..2, i.e. parallel class sq + 2)
// ---------------------------------------------------------------------------
using Grid3 = int[num_real_sq][order][order];
struct GridBox { Grid3 g; };

// ---------------------------------------------------------------------------
// Globals / bookkeeping
// ---------------------------------------------------------------------------
std::unordered_set<Fingerprint128> certificates;
std::vector<GridBox> all_cert_grids;     // one grid per distinct certificate (a few dozen, so cheap)
long long cert_count = 0;
bool first_certificate_printed = false;

std::ofstream binary_output;
string output_file = "templates_44222.bin";

// Precomputed variable index -> (layer, row, col), 1-based, l in 0..k-1
struct VarIndexInfo { int8_t l, r, c; };
static VarIndexInfo var_lookup[k * order * order + 1];

// Timing accumulators
std::chrono::duration<double> total_template_build{0.0};
std::chrono::duration<double> total_isomorphism{0.0};
std::chrono::duration<double> total_cert_creation{0.0};
std::chrono::duration<double> total_file_write{0.0};

long long count_template_build = 0;
long long count_isomorphism = 0;
long long count_cert_creation = 0;
long long count_file_write = 0;

auto t_last_recorded = std::chrono::steady_clock::now();

static DEFAULTOPTIONS_GRAPH(options);
statsblk stats;

// ---------------------------------------------------------------------------
// Nauty graph layout (3 real frequency squares):
//   cells 0..99, rows 100..109, cols 110..119,
//   symbol nodes 120..125 (3 squares x 2 values),
//   R = 126, C = 127 (row/column hubs), S0, S1, S2 = 128..130 (per-square connectors); N_NAUTY padded to 144
// ---------------------------------------------------------------------------
constexpr int point_count = order * order;                  // 100
constexpr int ROW_BASE    = point_count;                    // 100..109
constexpr int COL_BASE    = point_count + order;            // 110..119
constexpr int SYM_BASE    = point_count + 2 * order;        // 120..125
constexpr int R_VERT      = SYM_BASE + 2 * num_real_sq;     // 126
constexpr int C_VERT      = R_VERT + 1;                     // 127
constexpr int S_BASE      = C_VERT + 1;                     // 128..130

constexpr int N_NAUTY = 144;                                // padded, > S_BASE + num_real_sq
constexpr int M_NAUTY = (N_NAUTY + WORDSIZE - 1) / WORDSIZE;

static inline int symbol_vertex(int sq, int val) { return SYM_BASE + sq * 2 + val; }
static inline int s_connector(int sq)             { return S_BASE + sq; }

static setword base_graph[N_NAUTY * M_NAUTY] = {0};  // edges independent of the template
static bool base_ready = false;

static int init_lab[N_NAUTY];                        // fixed initial ordered partition (copied before each densenauty call)
static int init_ptn[N_NAUTY];

static setword* adj_reuse   = nullptr;               // reusable buffers
static setword* canon_reuse = nullptr;

static void add_edge(setword* g, int a, int b) {
	ADDELEMENT(g + a * M_NAUTY, b);
	ADDELEMENT(g + b * M_NAUTY, a);
}

void init_base_graph() {
	if (base_ready) return;

	for (int r = 0; r < order; ++r) {
		for (int c = 0; c < order; ++c) {
			int id = r * order + c;
			add_edge(base_graph, id, ROW_BASE + r);
			add_edge(base_graph, id, COL_BASE + c);
		}
		add_edge(base_graph, ROW_BASE + r, R_VERT);
		add_edge(base_graph, COL_BASE + r, C_VERT);
	}

	// Symbol vertices to their per-square connector
	for (int sq = 0; sq < num_real_sq; ++sq)
		for (int v = 0; v < symbol_count; ++v)
			add_edge(base_graph, symbol_vertex(sq, v), s_connector(sq));

	base_ready = true;
}

void init_fixed_partition() {
	for (int i = 0; i < N_NAUTY; ++i) {
		init_lab[i] = i;
		init_ptn[i] = 1;
	}
	init_ptn[SYM_BASE + 2 * num_real_sq - 1] = 0;  // end of "grey" block: cells + rows + cols + symbol nodes
	init_ptn[C_VERT] = 0;                          // end of "red" block: R, C (so transposing rows <-> columns is allowed)
	init_ptn[S_BASE + num_real_sq - 1] = 0;        // end of "blue" block: S0..S2 (so frequency squares may be reordered)
	init_ptn[N_NAUTY - 1] = 0;                     // end of trailing (padding) block
}

void build_graph_fast(const Grid3& grid, setword* g) {
	memcpy(g, base_graph, N_NAUTY * M_NAUTY * sizeof(setword));
	for (int r = 0; r < order; ++r)
		for (int c = 0; c < order; ++c)
			for (int sq = 0; sq < num_real_sq; ++sq)
				add_edge(g, r * order + c, symbol_vertex(sq, grid[sq][r][c]));
}

static Fingerprint128 fingerprint_of_grid(const Grid3& grid, bool want_group_size = false, double* group_size = nullptr) {
	if (!adj_reuse)   adj_reuse   = (setword*)calloc(N_NAUTY * M_NAUTY, sizeof(setword));
	if (!canon_reuse) canon_reuse = (setword*)calloc(N_NAUTY * M_NAUTY, sizeof(setword));
	build_graph_fast(grid, adj_reuse);

	int lab[N_NAUTY], ptn[N_NAUTY], orbits[N_NAUTY] = {0};
	memcpy(lab, init_lab, sizeof(lab));
	memcpy(ptn, init_ptn, sizeof(ptn));
	densenauty(adj_reuse, lab, ptn, orbits, &options, &stats, M_NAUTY, N_NAUTY, canon_reuse);

	if (want_group_size && group_size)  // nauty reports |Aut| as grpsize1 * 10^grpsize2
		*group_size = stats.grpsize1 * std::pow(10.0, stats.grpsize2);
	return compute_fingerprint(canon_reuse, N_NAUTY, M_NAUTY);
}

// ---------------------------------------------------------------------------
// Binary output (format described at the top of the file)
// ---------------------------------------------------------------------------
void generate_file(const Grid3& grid) {
	auto t_start = std::chrono::steady_clock::now();

	constexpr int total_bits  = num_real_sq * order * order;   // 300
	constexpr int total_bytes = (total_bits + 7) / 8;          // 38
	unsigned char buffer[total_bytes] = {0};

	int bit_index = 0;
	for (int sq = 0; sq < num_real_sq; ++sq)
		for (int r = 0; r < order; ++r)
			for (int c = 0; c < order; ++c) {
				if (grid[sq][r][c])
					buffer[bit_index / 8] |= (1 << (bit_index % 8));
				++bit_index;
			}

	binary_output.write(reinterpret_cast<const char*>(buffer), total_bytes);
	if (!binary_output) {
		std::cerr << "FATAL: write failed at certificate #" << cert_count << ". Disk full or I/O error.\n";
		std::exit(EXIT_FAILURE);
	}

	total_file_write += std::chrono::steady_clock::now() - t_start;
	count_file_write++;
}

// ---------------------------------------------------------------------------
// SAT helpers. Each helper that allocates auxiliary variables takes the running variable counter by reference, so the same code serves both the template
// search (global var_cnt) and the refinement check (its own counter).
// ---------------------------------------------------------------------------
static int var_cnt = 0;
static int new_var() { return ++var_cnt; }

// get1DIndex(l, r, c, s): l indexes the parallel class (0 = rows, 1 = columns, 2..k-1 = the real frequency squares); (r, c) is the point;
// s in {0,1} selects the literal for value 0 (negative) or value 1 (positive) of the corresponding boolean variable
static inline int get1DIndex(int l, int r, int c, int s) {
	int index = k * order * r + k * c + l + 1;
	return (s == 0) ? -index : index;
}

static void addImplicationClause(CaDiCaL::Solver& solver, const std::vector<int>& antecedent, const std::vector<int>& consequent) {
	std::vector<int> clause;
	clause.reserve(antecedent.size() + consequent.size());
	for (int x : antecedent) clause.push_back(-x);
	for (int y : consequent) clause.push_back(y);
	solver.clause(clause);
}

// New variable v with v <-> (AND of lits)
static int newAndVar(CaDiCaL::Solver& solver, const std::vector<int>& lits, int& counter) {
	int v = ++counter;
	for (int lit : lits) addImplicationClause(solver, {v}, {lit});
	addImplicationClause(solver, lits, {v});
	return v;
}

// Sequential-counter cardinality encoding: at least `min_val` and at most `max_val` of `var_list` are true
static void addCardinalityClauses(CaDiCaL::Solver& solver, const std::vector<int>& var_list, int min_val, int max_val, int& counter) {
	int n = (int)var_list.size();
	int kk = max_val + 1;
	int l = min_val;

	solver.resize(counter + (n + 1) * (kk + 1));

	std::vector<std::vector<int>> s(n + 1, std::vector<int>(kk + 1));
	for (int i = 0; i <= n; ++i)
		for (int j = 0; j <= kk; ++j)
			s[i][j] = ++counter;

	for (int i = 0; i <= n; ++i)  addImplicationClause(solver, {}, {s[i][0]});
	for (int j = 1; j <= kk; ++j) addImplicationClause(solver, {s[0][j]}, {});
	for (int j = 1; j <= l; ++j)  addImplicationClause(solver, {}, {s[n][j]});
	for (int i = 1; i <= n; ++i)  addImplicationClause(solver, {s[i][kk]}, {});

	for (int i = 1; i <= n; ++i)
		for (int j = 1; j <= kk; ++j) {
			addImplicationClause(solver, {s[i - 1][j]}, {s[i][j]});
			addImplicationClause(solver, {var_list[i - 1], s[i - 1][j - 1]}, {s[i][j]});
			if (j <= l) {
				addImplicationClause(solver, {s[i][j]}, {s[i - 1][j], var_list[i - 1]});
				addImplicationClause(solver, {s[i][j]}, {s[i - 1][j - 1]});
			}
		}
}

// ---------------------------------------------------------------------------
// Template encoding
// ---------------------------------------------------------------------------

// Standard MOFS orthogonality between two frequency squares: each (symbol1, symbol2) combination must co-occur exactly frequencies1[s]*frequencies2[t] times
static void addOrthogonalityClauses(CaDiCaL::Solver& solver, int square1, int square2, const int* frequencies1, const int* frequencies2) {
	for (int s = 0; s < symbol_count; ++s)
		for (int t = 0; t < symbol_count; ++t) {
			std::vector<int> point_pairs;
			point_pairs.reserve(order * order);
			for (int x = 0; x < order; ++x)
				for (int y = 0; y < order; ++y)
					point_pairs.push_back(newAndVar(solver, {get1DIndex(square1, x, y, s), get1DIndex(square2, x, y, t)}, var_cnt));

			int expected = frequencies1[s] * frequencies2[t];
			addCardinalityClauses(solver, point_pairs, expected, expected, var_cnt);
		}
}

static inline const int* frequenciesFor(int square_index, int freq_buf[2]) {
	int lam = relation_type[square_index];
	freq_buf[0] = order - lam;
	freq_buf[1] = lam;
	return freq_buf;
}

// Closed-form point-type count t_b for a length-k bit-string type b (Gill & Wanless equations (9)/(10), generalised to k classes)
static double computePointTypeCount(const int (&b)[k]) {
	double g[k];
	for (int i = 0; i < k; ++i) g[i] = order / 2.0 - relation_type[i];

	double tb = std::pow((double)order, 2.0) / std::pow(2.0, k - 1);

	double coeff1 = order / std::pow(2.0, k - 2);
	for (int i = 0; i < k; ++i)
		tb += coeff1 * ((b[i] % 2 == 0) ? 1.0 : -1.0) * g[i];

	for (int i = 0; i < k; ++i)
		for (int j = i + 1; j < k; ++j)
			tb += 0.25 * (((b[i] + b[j]) % 2 == 0) ? 1.0 : -1.0) * g[i] * g[j];

	return tb;
}

// For each (F0,F1,F2) pattern: it must occur exactly `times` times in every row r of [r0,r1) (over columns [c0,c1)) and in every column c of [c0,c1) (over rows [r0,r1))
static void addPatternCountsPerLine(CaDiCaL::Solver& solver, const int (*patterns)[num_real_sq], int num_patterns,
									int r0, int r1, int c0, int c1, int times) {
	auto occurrence = [&](int r, int c, const int* pat) {
		std::vector<int> lits;
		for (int l = 0; l < num_real_sq; ++l)
			lits.push_back(get1DIndex(l + 2, r, c, pat[l]));
		return newAndVar(solver, lits, var_cnt);
	};

	for (int p = 0; p < num_patterns; ++p) {
		for (int r = r0; r < r1; ++r) {
			std::vector<int> occ;
			for (int c = c0; c < c1; ++c) occ.push_back(occurrence(r, c, patterns[p]));
			addCardinalityClauses(solver, occ, times, times, var_cnt);
		}
		for (int c = c0; c < c1; ++c) {
			std::vector<int> occ;
			for (int r = r0; r < r1; ++r) occ.push_back(occurrence(r, c, patterns[p]));
			addCardinalityClauses(solver, occ, times, times, var_cnt);
		}
	}
}

// Lemma 3.4 of the paper: Q1 (relational rows x relational columns) contains each of the four weight-odd patterns once per row/column; Q4 (non-relational
// rows x columns) contains each of the three weight-1 patterns twice per row/column (Q2, Q3 are all-zero in the frequency squares and are implied by the point counts)
static void addLemma34Clauses(CaDiCaL::Solver& solver) {
	const int relRows = relation_type[0];
	const int relCols = relation_type[1];

	static const int q1_patterns[4][num_real_sq] = { {0,0,1}, {0,1,0}, {1,0,0}, {1,1,1} };   // 11001, 11010, 11100, 11111
	static const int q4_patterns[3][num_real_sq] = { {0,0,1}, {0,1,0}, {1,0,0} };            // 00001, 00010, 00100

	addPatternCountsPerLine(solver, q1_patterns, 4, 0, relRows, 0, relCols, 1);
	addPatternCountsPerLine(solver, q4_patterns, 3, relRows, order, relCols, order, 2);
}

// Directly add a cardinality constraint enforcing exactly t_b points of each point type b (length-k bit string; weight must have the parity chi of the relation)
static void addPointTypeCardinalityClauses(CaDiCaL::Solver& solver) {
	int sum_lambda = 0;
	for (int i = 0; i < k; ++i) sum_lambda += relation_type[i];
	int chi = (sum_lambda / 2) % 2;

	int b[k];
	for (int mask = 0; mask < (1 << k); ++mask) {
		int weight = 0;
		for (int i = 0; i < k; ++i) {
			b[i] = (mask >> i) & 1;
			weight += b[i];
		}

		int tb_int = 0;
		if (weight % 2 == chi) {
			double tb = computePointTypeCount(b);
			tb_int = (int)std::llround(tb);
			if (std::fabs(tb - tb_int) >= 1e-6) {
				std::cerr << "Non-integer point count for type; relation_type may be infeasible\n";
				std::exit(EXIT_FAILURE);
			}
			if (tb_int < 0) {
				std::cerr << "Negative point count; relation_type is infeasible\n";
				std::exit(EXIT_FAILURE);
			}
		}

		std::vector<int> type_vars;
		type_vars.reserve(order * order);
		for (int x = 0; x < order; ++x)
			for (int y = 0; y < order; ++y) {
				std::vector<int> literals;
				for (int l = 0; l < k; ++l) literals.push_back(get1DIndex(l, x, y, b[l]));
				type_vars.push_back(newAndVar(solver, literals, var_cnt));
			}

		addCardinalityClauses(solver, type_vars, tb_int, tb_int, var_cnt);
	}
}

// Lex-leader constraint: the bit-string a_literals is lexicographically <= b_literals (same length, MSB first)
static void addLexLeaderChain(CaDiCaL::Solver& solver, const std::vector<int>& a_literals, const std::vector<int>& b_literals) {
	int m = (int)a_literals.size();
	int eq_prev = 0;  // 0 means "no variable" (true)

	for (int t = 0; t < m; ++t) {
		int a_t = a_literals[t];
		int b_t = b_literals[t];

		std::vector<int> antecedent;
		if (eq_prev != 0) antecedent.push_back(eq_prev);
		antecedent.push_back(a_t);
		addImplicationClause(solver, antecedent, {b_t});

		if (t == m - 1) break;

		int eq_t = new_var();
		std::vector<int> prefix;
		if (eq_prev != 0) prefix.push_back(eq_prev);

		if (eq_prev != 0)
			addImplicationClause(solver, {eq_t}, {eq_prev});
		addImplicationClause(solver, {eq_t}, {-a_t, b_t});
		addImplicationClause(solver, {eq_t}, {-b_t, a_t});

		{ std::vector<int> ant = prefix; ant.push_back(a_t);  ant.push_back(b_t);  addImplicationClause(solver, ant, {eq_t}); }
		{ std::vector<int> ant = prefix; ant.push_back(-a_t); ant.push_back(-b_t); addImplicationClause(solver, ant, {eq_t}); }

		eq_prev = eq_t;
	}
}

// Swap symmetry between two squares of equal lambda. UNUSED: it conflicts with the fixed Q1 block (fixQ1Clauses), which already orders the squares.
[[maybe_unused]] static void addEqualLambdaSquareSwapBreaking(CaDiCaL::Solver& solver, int square_i, int square_j) {
	if (relation_type[square_i] != relation_type[square_j]) {
		std::cerr << "Squares " << square_i << " and " << square_j << " do not have equal lambda\n";
		std::exit(EXIT_FAILURE);
	}
	std::vector<int> a_literals, b_literals;
	for (int x = 0; x < order; ++x)
		for (int y = 0; y < order; ++y) {
			a_literals.push_back(get1DIndex(square_i, x, y, 1));
			b_literals.push_back(get1DIndex(square_j, x, y, 1));
		}
	addLexLeaderChain(solver, a_literals, b_literals);
}

// Break the residual permutation symmetry among the non-relational rows (and columns), which the fixed Q1 block leaves free
static void addResidualRowColumnPermutationBreaking(CaDiCaL::Solver& solver) {
	for (int r1 = relation_type[0]; r1 + 1 < order; ++r1) {
		int r2 = r1 + 1;
		std::vector<int> a_literals, b_literals;
		for (int y = 0; y < order; ++y)
			for (int l = 2; l < k; ++l) {
				a_literals.push_back(get1DIndex(l, r1, y, 1));
				b_literals.push_back(get1DIndex(l, r2, y, 1));
			}
		addLexLeaderChain(solver, a_literals, b_literals);
	}

	for (int c1 = relation_type[1]; c1 + 1 < order; ++c1) {
		int c2 = c1 + 1;
		std::vector<int> a_literals, b_literals;
		for (int x = 0; x < order; ++x)
			for (int l = 2; l < k; ++l) {
				a_literals.push_back(get1DIndex(l, x, c1, 1));
				b_literals.push_back(get1DIndex(l, x, c2, 1));
			}
		addLexLeaderChain(solver, a_literals, b_literals);
	}
}

// Break the row <-> column transpose symmetry (valid since relation_type[0] == relation_type[1])
static void addTransposeSymmetryBreaking(CaDiCaL::Solver& solver) {
	auto sigma = [](int l) { return l == 0 ? 1 : (l == 1 ? 0 : l); };

	std::vector<int> a_literals, b_literals;
	for (int x = 0; x < order; ++x)
		for (int y = 0; y < order; ++y)
			for (int l = 0; l < k; ++l) {
				a_literals.push_back(get1DIndex(l, x, y, 1));
				b_literals.push_back(get1DIndex(sigma(l), y, x, 1));
			}
	addLexLeaderChain(solver, a_literals, b_literals);
}

// The 4x4 relational block Q1 (identical for all templates, see Figure 2 of the paper); entry = (F0,F1,F2) at that cell
static const int kQ1Pattern[4][4][num_real_sq] = {
	{ {1,1,1}, {1,0,0}, {0,1,0}, {0,0,1} },
	{ {1,0,0}, {1,1,1}, {0,0,1}, {0,1,0} },
	{ {0,1,0}, {0,0,1}, {1,1,1}, {1,0,0} },
	{ {0,0,1}, {0,1,0}, {1,0,0}, {1,1,1} },
};

static void fixQ1Clauses(CaDiCaL::Solver& solver) {
	for (int r = 0; r < 4; ++r)
		for (int c = 0; c < 4; ++c)
			for (int sq = 0; sq < num_real_sq; ++sq)
				solver.clause(get1DIndex(sq + 2, r, c, kQ1Pattern[r][c][sq]));  // +2: classes 0,1 are rows/cols
}

void create_encoding(CaDiCaL::Solver& solver) {
	var_cnt = k * order * order;

	// Which rows/columns are relational (the first relation_type[0] rows / relation_type[1] columns)
	for (int x = 0; x < order; ++x)
		for (int y = 0; y < order; ++y) {
			addImplicationClause(solver, {}, {get1DIndex(0, x, y, x < relation_type[0] ? 1 : 0)});
			addImplicationClause(solver, {}, {get1DIndex(1, x, y, y < relation_type[1] ? 1 : 0)});
		}

	// Each real frequency square has the correct frequency in every row and column
	for (int l = 2; l < k; ++l) {
		int freq[2];
		frequenciesFor(l, freq);
		for (int x = 0; x < order; ++x)
			for (int z = 0; z < symbol_count; ++z) {
				std::vector<int> row_vars, col_vars;
				for (int y = 0; y < order; ++y) {
					row_vars.push_back(get1DIndex(l, x, y, z));
					col_vars.push_back(get1DIndex(l, y, x, z));
				}
				addCardinalityClauses(solver, row_vars, freq[z], freq[z], var_cnt);
				addCardinalityClauses(solver, col_vars, freq[z], freq[z], var_cnt);
			}
	}

	// Every pair of real frequency squares is mutually orthogonal
	for (int i = 2; i < k; ++i)
		for (int j = i + 1; j < k; ++j) {
			int fi[2], fj[2];
			frequenciesFor(i, fi);
			frequenciesFor(j, fj);
			addOrthogonalityClauses(solver, i, j, fi, fj);
		}

	addPointTypeCardinalityClauses(solver);

	// Symmetry breaking / structure for relation_type = {4,4,2,2,2}
	addResidualRowColumnPermutationBreaking(solver);
	addLemma34Clauses(solver);
	addTransposeSymmetryBreaking(solver);
	fixQ1Clauses(solver);
}

// ---------------------------------------------------------------------------
// Reporting helpers
// ---------------------------------------------------------------------------
static void print_grid(const Grid3& grid) {
	for (int r = 0; r < order; ++r) {
		for (int c = 0; c < order; ++c) {
			for (int sq = 0; sq < num_real_sq; ++sq)
				std::cout << grid[sq][r][c];
			std::cout << ' ';
		}
		std::cout << '\n';
	}
}

// ---------------------------------------------------------------------------
// Exhaustive-search propagator policy: for every full solution, extract the 3-square template grid, canonicalise it with nauty, and (if new) record it and
// write it to the output file
// ---------------------------------------------------------------------------
struct TemplatePolicy {
	mutable long long sol_count = 0;

	explicit operator bool() const { return true; }

	bool operator()(const std::vector<int>& solution) const {
		auto t_build_start = std::chrono::steady_clock::now();

		Grid3 grid;
		std::memset(grid, -1, sizeof(grid));

		constexpr int max_grid_var = k * order * order;
		static thread_local std::vector<char> var_true(max_grid_var + 1, 0);
		std::fill(var_true.begin(), var_true.end(), 0);

		for (int v : solution)
			if (v > 0 && v <= max_grid_var)
				var_true[v] = 1;

		for (int i = 1; i <= max_grid_var; ++i) {
			const auto& info = var_lookup[i];
			if (info.l >= 2)
				grid[info.l - 2][info.r][info.c] = var_true[i] ? 1 : 0;
		}

		auto t_build_end = std::chrono::steady_clock::now();
		total_template_build += t_build_end - t_build_start;
		count_template_build++;

		// Canonical form (graph build + nauty)
		double group_size = 0.0;
		auto t_iso_start = std::chrono::steady_clock::now();
		Fingerprint128 cert = fingerprint_of_grid(grid, true, &group_size);
		auto t_iso_end = std::chrono::steady_clock::now();
		total_isomorphism += t_iso_end - t_iso_start;
		count_isomorphism++;

		if (certificates.insert(cert).second) {
			++cert_count;
			total_cert_creation += std::chrono::steady_clock::now() - t_iso_end;
			count_cert_creation++;

			if (!first_certificate_printed) {
				std::cout << "\n===== First certificate found =====\n";
				print_grid(grid);
				std::cout << "Automorphism group size (|Aut(T)| incl. graph-level symmetry): " << group_size << "\n";
				std::cout << "====================================\n\n";
				first_certificate_printed = true;
			}

			all_cert_grids.emplace_back();
			std::memcpy(all_cert_grids.back().g, grid, sizeof(Grid3));

			generate_file(grid);
			if (cert_count % 100 == 0)
				std::cout << "new certificate, #" << cert_count << "\n";
		}

		if (++sol_count % 15000 == 0)
			std::cout << sol_count << " template solutions processed ("
					  << std::chrono::duration<double>(std::chrono::steady_clock::now() - t_last_recorded).count() << "s)\n";
		return true;
	}

	static constexpr bool notifyAssignment = false;
	static constexpr bool earlyClause      = false;
	static constexpr bool minimizeClause   = false;
};

long long find_solutions() {
	auto timer = std::chrono::steady_clock::now();
	constexpr int max_var = k * order * order;   // = |get1DIndex(k-1, order-1, order-1, 1)|
	std::vector<int> observe;
	observe.reserve(max_var);
	for (int i = 0; i < max_var; ++i)
		observe.push_back(i + 1);

	ExhaustiveSearchOptions templateOptions;
	templateOptions.to_observe = observe;
	templateOptions.only_neg = true;
	templateOptions.can_forget = true;

	CaDiCaL::Solver solver;
	solver.set("inprocessing", 0);
	solver.set("factor", 0);
	solver.set("factorcheck", 0);
	solver.declare_more_variables(max_var);
	create_encoding(solver);

	ExhaustiveSearch<TemplatePolicy> propagator(&solver, templateOptions);
	solver.solve();

	std::cout << propagator.get_solution_count() << " template solutions found and tested in "
			  << std::chrono::duration<double>(std::chrono::steady_clock::now() - timer).count() << "s\n";
	return propagator.get_solution_count();
}

// ---------------------------------------------------------------------------
// Reference templates: the 30 templates of the paper's Table 2 (type 4^2 2^3). Each row of the table is the Q4 block (6x6): a digit per cell, 1 -> F0 = 1,
// 2 -> F1 = 1, 3 -> F2 = 1. The Q1 block is kQ1Pattern, Q2/Q3 are zero.
// ---------------------------------------------------------------------------
static const char* const kPaperTable2[30][6] = {
	{"112233","121323","223131","233112","312321","331212"},
	{"112233","112323","231132","231312","323121","323211"},
	{"112233","121323","213312","233121","321231","332112"},
	{"112233","112233","223311","231312","323121","331122"},
	{"112233","121323","223311","232131","313212","331122"},
	{"112233","112233","231312","233121","321321","323112"},
	{"112233","122313","223311","233121","311232","331122"},
	{"112233","112233","231312","231312","323121","323121"},
	{"112233","112233","223311","223311","331122","331122"},
	{"112233","232113","311232","321321","233121","123312"},
	{"112233","112323","231132","233211","321321","323112"},
	{"112233","112323","223131","231312","323211","331122"},
	{"112233","132213","221331","231312","323121","313122"},
	{"112233","232113","311232","321312","233121","123321"},
	{"112233","113322","231123","232311","321231","323112"},
	{"112233","112323","231132","233121","321312","323211"},
	{"112233","112323","231132","233211","321312","323121"},
	{"112233","112323","231231","233112","321321","323112"},
	{"112233","121323","212331","233211","323112","331122"},
	{"112233","112323","223131","231312","323121","331212"},
	{"112233","113322","231213","232131","321321","323112"},
	{"112233","112233","231312","231321","323112","323121"},   // * (special square ordering, paper section 6.1)
	{"112233","232113","231231","321312","313122","123321"},
	{"112233","112323","221331","233112","323112","331221"},   // dagger
	{"112233","113322","231213","233121","321312","322131"},
	{"112233","113322","231213","232131","321312","323121"},
	{"112233","121323","213132","231321","323211","332112"},
	{"112233","121323","212331","233112","323211","331122"},
	{"112233","112323","221331","233112","323121","331212"},
	{"112233","113322","231123","231231","322311","323112"},
};

static void build_reference_template(const char* const q4rows[6], Grid3& grid) {
	std::memset(grid, 0, sizeof(Grid3));

	for (int r = 0; r < 4; ++r)
		for (int c = 0; c < 4; ++c)
			for (int sq = 0; sq < num_real_sq; ++sq)
				grid[sq][r][c] = kQ1Pattern[r][c][sq];

	for (int r = 0; r < 6; ++r)
		for (int c = 0; c < 6; ++c) {
			int digit = q4rows[r][c] - '0';
			for (int sq = 0; sq < num_real_sq; ++sq)
				grid[sq][4 + r][4 + c] = (digit == sq + 1) ? 1 : 0;
		}
}

static std::vector<Fingerprint128> reference_fingerprints() {
	std::vector<Fingerprint128> fps;
	for (auto& rows : kPaperTable2) {
		Grid3 g;
		build_reference_template(rows, g);
		fps.push_back(fingerprint_of_grid(g));
	}
	return fps;
}

static bool is_in(const Fingerprint128& fp, const std::vector<Fingerprint128>& set) {
	for (auto& f : set) if (fp == f) return true;
	return false;
}

#if RUN_REFERENCE_CHECK
static void run_reference_check() {
	std::cout << "\n===== Reference check against paper's Table 2 (30 templates) =====\n";
	std::vector<Fingerprint128> ref_fps = reference_fingerprints();

	int ref_dup = 0;
	for (size_t i = 0; i < ref_fps.size(); ++i)
		for (size_t j = i + 1; j < ref_fps.size(); ++j)
			if (ref_fps[i] == ref_fps[j]) { std::cout << "REF DUPLICATE: " << i << "," << j << "\n"; ++ref_dup; }
	std::cout << "reference-set internal duplicates: " << ref_dup << " (expect 0; if >0 the decode of Table 2 is wrong)\n";

	int matched = 0;
	for (auto& gb : all_cert_grids)
		if (is_in(fingerprint_of_grid(gb.g), ref_fps)) ++matched;
	std::cout << "of our " << all_cert_grids.size() << " found certificates, " << matched << " match one of the 30 reference templates\n";

	int ref_found = 0;
	for (auto& rfp : ref_fps) {
		for (auto& gb : all_cert_grids)
			if (fingerprint_of_grid(gb.g) == rfp) { ++ref_found; break; }
	}
	std::cout << ref_found << " of the 30 reference templates were found by our search\n";
	std::cout << "===============================================\n\n";
}
#endif

// ---------------------------------------------------------------------------
// Refinement checker: is there a genuine set of 3 MOLS(10) whose symbol homotopy (8 symbols -> value 0, 2 symbols -> value 1) gives this template's grid? This is
// the existence-of-a-net-refinement condition of the paper's Algorithm 1, and is strictly stronger than the counting constraints used to enumerate templates.
// Returns the CaDiCaL result: 10 = SAT (refinable), 20 = UNSAT (not refinable), 0 = timed out.
// ---------------------------------------------------------------------------
#if RUN_REFINEMENT_CHECK
static int template_has_refinement(const Grid3& grid, double timeout_seconds) {
	CaDiCaL::Solver solver;
	solver.set("inprocessing", 0);
	solver.set("factor", 0);
	solver.set("factorcheck", 0);

	// AV(l,r,c,s): cell (r,c) of square l has symbol s;  SV(l,s): symbol s of square l is relational (maps to value 1)
	auto AV = [&](int l, int r, int c, int s) { return ((l * order + r) * order + c) * order + s + 1; };
	int max_assign = num_real_sq * order * order * order;
	auto SV = [&](int l, int s) { return max_assign + l * order + s + 1; };
	int cnt = max_assign + num_real_sq * order;
	solver.declare_more_variables(cnt);

	for (int l = 0; l < num_real_sq; ++l) {
		// Latin square constraints (cell, row, column)
		for (int r = 0; r < order; ++r) {
			for (int c = 0; c < order; ++c) {
				std::vector<int> cl;
				for (int s = 0; s < order; ++s) cl.push_back(AV(l, r, c, s));
				solver.clause(cl);
				for (int s1 = 0; s1 < order; ++s1)
					for (int s2 = s1 + 1; s2 < order; ++s2)
						solver.clause({-AV(l, r, c, s1), -AV(l, r, c, s2)});
			}
			for (int s = 0; s < order; ++s) {
				std::vector<int> cl;
				for (int c = 0; c < order; ++c) cl.push_back(AV(l, r, c, s));
				solver.clause(cl);
				for (int c1 = 0; c1 < order; ++c1)
					for (int c2 = c1 + 1; c2 < order; ++c2)
						solver.clause({-AV(l, r, c1, s), -AV(l, r, c2, s)});
			}
		}
		for (int c = 0; c < order; ++c)
			for (int s = 0; s < order; ++s) {
				std::vector<int> cl;
				for (int r = 0; r < order; ++r) cl.push_back(AV(l, r, c, s));
				solver.clause(cl);
				for (int r1 = 0; r1 < order; ++r1)
					for (int r2 = r1 + 1; r2 < order; ++r2)
						solver.clause({-AV(l, r1, c, s), -AV(l, r2, c, s)});
			}

		// exactly relation_type[l+2] of the symbols are relational
		std::vector<int> symvars;
		for (int s = 0; s < order; ++s) symvars.push_back(SV(l, s));
		addCardinalityClauses(solver, symvars, relation_type[l + 2], relation_type[l + 2], cnt);

		// the symbol used at (r,c) must have the relational status given by grid[l][r][c]
		for (int r = 0; r < order; ++r)
			for (int c = 0; c < order; ++c)
				for (int s = 0; s < order; ++s) {
					if (grid[l][r][c] == 1)
						addImplicationClause(solver, {AV(l, r, c, s)}, {SV(l, s)});
					else
						addImplicationClause(solver, {AV(l, r, c, s), SV(l, s)}, {});
				}
	}

	// pairwise (full, 10-symbol) orthogonality of the 3 squares
	for (int i = 0; i < num_real_sq; ++i)
		for (int j = i + 1; j < num_real_sq; ++j)
			for (int a = 0; a < order; ++a)
				for (int b = 0; b < order; ++b) {
					std::vector<int> pair_vars;
					pair_vars.reserve(order * order);
					for (int r = 0; r < order; ++r)
						for (int c = 0; c < order; ++c)
							pair_vars.push_back(newAndVar(solver, {AV(i, r, c, a), AV(j, r, c, b)}, cnt));
					addCardinalityClauses(solver, pair_vars, 1, 1, cnt);
				}

	CubeTimeoutTerminator term(timeout_seconds);
	solver.connect_terminator(&term);
	int res = solver.solve();
	if (res == 0)
		std::cout << "  [refinement check timed out after " << timeout_seconds << "s -- inconclusive]\n";
	return res;
}

static void run_refinement_check_on_all() {
	std::cout << "\n===== Refinement check: testing all " << all_cert_grids.size() << " templates for at least one net refinement =====\n";
	int refinable = 0, unknown = 0;
	std::vector<int> refinable_indices;

	for (size_t idx = 0; idx < all_cert_grids.size(); ++idx) {
		auto t0 = std::chrono::steady_clock::now();
		int res = template_has_refinement(all_cert_grids[idx].g, REFINEMENT_TIMEOUT_S);
		double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
		std::cout << "template #" << idx << ": " << (res == 10 ? "REFINABLE" : res == 0 ? "UNKNOWN (timeout)" : "no refinement") << " (" << secs << "s)\n";
		std::cout.flush();
		if (res == 10) { ++refinable; refinable_indices.push_back((int)idx); }
		if (res == 0)  ++unknown;
	}

	std::cout << "\n" << refinable << " of " << all_cert_grids.size() << " templates have at least one net refinement.\n";
	std::cout << unknown << " of " << all_cert_grids.size() << " templates are unknown (timed out).\n";

	std::vector<Fingerprint128> ref_fps = reference_fingerprints();
	int refinable_and_matched = 0;
	for (int idx : refinable_indices)
		if (is_in(fingerprint_of_grid(all_cert_grids[idx].g), ref_fps)) ++refinable_and_matched;
	std::cout << "of the " << refinable << " refinable templates, " << refinable_and_matched << " match one of the 30 reference templates\n";
	std::cout << "===============================================\n\n";
}
#endif

// ---------------------------------------------------------------------------
// Optional debugging checks
// ---------------------------------------------------------------------------
#if RUN_DEBUG_CHECKS
// Template-isomorphism operations must preserve the nauty fingerprint; if not, the nauty graph/partition has a bug splitting isomorphism classes
static void run_isomorphism_selftest() {
	if (all_cert_grids.empty()) { std::cout << "[selftest] no grid captured yet, skipping\n"; return; }
	const Grid3& base = all_cert_grids[0].g;
	Fingerprint128 base_fp = fingerprint_of_grid(base);
	std::cout << "\n===== Isomorphism self-test =====\n";

	auto report = [&](const char* name, const Grid3& g) {
		std::cout << name << ": " << (fingerprint_of_grid(g) == base_fp ? "YES" : "NO") << "\n";
	};

	{ Grid3 g; memcpy(g, base, sizeof(Grid3));                                  // swap relational rows 0,1
	  for (int sq = 0; sq < num_real_sq; ++sq) for (int c = 0; c < order; ++c) std::swap(g[sq][0][c], g[sq][1][c]);
	  report("relational row-swap (0,1) match", g); }
	{ Grid3 g; memcpy(g, base, sizeof(Grid3));                                  // swap relational columns 0,1
	  for (int sq = 0; sq < num_real_sq; ++sq) for (int r = 0; r < order; ++r) std::swap(g[sq][r][0], g[sq][r][1]);
	  report("relational col-swap (0,1) match", g); }
	{ Grid3 g; memcpy(g, base, sizeof(Grid3));                                  // swap non-relational rows 4,5
	  for (int sq = 0; sq < num_real_sq; ++sq) for (int c = 0; c < order; ++c) std::swap(g[sq][4][c], g[sq][5][c]);
	  report("non-relational row-swap (4,5) match", g); }
	{ Grid3 g;                                                                  // reorder squares 0,1
	  for (int r = 0; r < order; ++r) for (int c = 0; c < order; ++c) { g[0][r][c] = base[1][r][c]; g[1][r][c] = base[0][r][c]; g[2][r][c] = base[2][r][c]; }
	  report("square-reorder (0,1) match", g); }
	{ Grid3 g;                                                                  // transpose
	  for (int r = 0; r < order; ++r) for (int c = 0; c < order; ++c) for (int sq = 0; sq < num_real_sq; ++sq) g[sq][r][c] = base[sq][c][r];
	  report("transpose match", g); }
	std::cout << "==================================\n\n";
}

static void dump_group_sizes() {
	std::vector<double> sizes;
	for (auto& gb : all_cert_grids) {
		double gs = 0.0;
		fingerprint_of_grid(gb.g, true, &gs);
		sizes.push_back(gs);
	}
	std::sort(sizes.begin(), sizes.end());
	std::cout << "\n===== Automorphism group sizes for all " << sizes.size() << " certificates =====\n";
	for (double s : sizes) std::cout << s << " ";
	std::cout << "\n===============================================\n\n";
}

static void dump_unmatched_examples(int max_examples = 3) {
	std::vector<Fingerprint128> ref_fps = reference_fingerprints();
	std::cout << "\n===== Unmatched (non-Table-2) example grids =====\n";
	int shown = 0;
	for (size_t idx = 0; idx < all_cert_grids.size() && shown < max_examples; ++idx) {
		if (is_in(fingerprint_of_grid(all_cert_grids[idx].g), ref_fps)) continue;
		std::cout << "--- unmatched grid #" << idx << " ---\n";
		print_grid(all_cert_grids[idx].g);
		std::cout << "\n";
		++shown;
	}
	std::cout << "===============================================\n\n";
}

// Re-check frequencies, pairwise orthogonality and point-type counts directly on a grid (independent of the SAT encoding)
static void verify_constraints_raw(const Grid3& grid, const char* label) {
	std::cout << "\n--- Raw constraint verification: " << label << " ---\n";
	bool all_ok = true;

	for (int sq = 0; sq < num_real_sq; ++sq) {
		int freq[2];
		frequenciesFor(sq + 2, freq);
		for (int a = 0; a < order; ++a) {
			int row_cnt[2] = {0,0}, col_cnt[2] = {0,0};
			for (int b = 0; b < order; ++b) { row_cnt[grid[sq][a][b]]++; col_cnt[grid[sq][b][a]]++; }
			if (row_cnt[0] != freq[0] || row_cnt[1] != freq[1]) { std::cout << "ROW FREQ VIOLATION sq=" << sq << " row=" << a << "\n"; all_ok = false; }
			if (col_cnt[0] != freq[0] || col_cnt[1] != freq[1]) { std::cout << "COL FREQ VIOLATION sq=" << sq << " col=" << a << "\n"; all_ok = false; }
		}
	}

	for (int i = 0; i < num_real_sq; ++i)
		for (int j = i + 1; j < num_real_sq; ++j) {
			int fi[2], fj[2];
			frequenciesFor(i + 2, fi);
			frequenciesFor(j + 2, fj);
			int joint[2][2] = {{0,0},{0,0}};
			for (int r = 0; r < order; ++r)
				for (int c = 0; c < order; ++c)
					joint[grid[i][r][c]][grid[j][r][c]]++;
			for (int s = 0; s < 2; ++s)
				for (int t = 0; t < 2; ++t)
					if (joint[s][t] != fi[s] * fj[t]) {
						std::cout << "ORTHOGONALITY VIOLATION sq" << i << "-sq" << j << " (" << s << "," << t << ") got=" << joint[s][t] << " expected=" << fi[s] * fj[t] << "\n";
						all_ok = false;
					}
		}

	std::vector<int> type_counts(1 << k, 0);   // type = x y F0 F1 F2 (x = row relational, y = column relational)
	for (int r = 0; r < order; ++r)
		for (int c = 0; c < order; ++c) {
			int x = (r < relation_type[0]) ? 1 : 0;
			int y = (c < relation_type[1]) ? 1 : 0;
			type_counts[(x << 4) | (y << 3) | (grid[0][r][c] << 2) | (grid[1][r][c] << 1) | grid[2][r][c]]++;
		}
	std::cout << "point type counts (x y F0 F1 F2 -> count):\n";
	for (int t = 0; t < (1 << k); ++t) {
		if (!type_counts[t]) continue;
		for (int b = 4; b >= 0; --b) std::cout << ((t >> b) & 1);
		std::cout << " -> " << type_counts[t] << "\n";
	}
	std::cout << (all_ok ? "ALL FREQUENCY/ORTHOGONALITY CHECKS PASSED\n" : "VIOLATIONS FOUND ABOVE\n");
	std::cout << "-----------------------------------\n";
}
#endif

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
int main(int argc, char* argv[]) {
	auto start_time = std::chrono::steady_clock::now();
	memset(&stats, 0, sizeof(stats));

	if (argc > 1) output_file = argv[1];

	binary_output.exceptions(std::ios::failbit | std::ios::badbit);
	try {
		binary_output.open(output_file, std::ios::binary | std::ios::out);
	} catch (const std::ios_base::failure&) {
		std::cerr << "Cannot open " << output_file << " for writing\n";
		return 1;
	}

	// Precompute variable index -> (l, r, c) lookup for the k*order*order base grid variables
	for (int v = 1; v <= k * order * order; ++v) {
		int idx = v - 1;
		var_lookup[v].r = idx / (k * order);
		int rem = idx % (k * order);
		var_lookup[v].c = rem / k;
		var_lookup[v].l = rem % k;
	}

	certificates.reserve(1 << 16);   // only a few dozen distinct templates are expected for type 4^2 2^3

	// One-time nauty setup
	init_base_graph();
	init_fixed_partition();
	nauty_check(WORDSIZE, M_NAUTY, N_NAUTY, NAUTYVERSIONID);
	options.getcanon = TRUE;
	options.writeautoms = FALSE;
	options.writemarkers = FALSE;
	options.defaultptn = FALSE;

	long long solutions = find_solutions();

	binary_output.flush();
	std::cout << "Wrote " << cert_count << " templates (38 bytes each) to " << output_file << "\n";

#if RUN_REFERENCE_CHECK
	run_reference_check();
#endif
#if RUN_DEBUG_CHECKS
	dump_unmatched_examples(3);
	dump_group_sizes();
	run_isomorphism_selftest();
	if (!all_cert_grids.empty()) verify_constraints_raw(all_cert_grids[0].g, "certificate #0");
#endif
#if RUN_REFINEMENT_CHECK
	run_refinement_check_on_all();
#endif

	binary_output.close();
	std::cout << "Total certificate count: " << certificates.size() << "\n";

	// -------------------- Timing summary --------------------
	std::cout << "\n===== Timing Summary =====\n";
	std::cout << std::fixed << std::setprecision(6);

	auto print_avg = [](const std::string& name, const std::chrono::duration<double>& total, long long count) {
		std::cout << name << ": total " << total.count() << "s, " << count << " calls";
		if (count > 0)
			std::cout << ", avg " << (total.count() / count) << "s";
		std::cout << "\n";
	};

	auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start_time);

	print_avg("Template build      ", total_template_build, count_template_build);
	print_avg("Graph build + nauty", total_isomorphism, count_isomorphism);
	print_avg("Certificate creation", total_cert_creation, count_cert_creation);
	print_avg("File write          ", total_file_write, count_file_write);
	print_avg("SAT Solver (incl. checks)",
			  elapsed - (total_template_build + total_isomorphism + total_cert_creation + total_file_write),
			  solutions);
	std::cout << "\nTotal elapsed: " << elapsed.count() << " seconds\n";

	return 0;
}
