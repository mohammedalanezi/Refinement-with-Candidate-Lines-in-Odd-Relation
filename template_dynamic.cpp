/* template_dynamic.cpp  (relation type 4^2 2^3, "44222")
 *
 * Enumerates pairs (Q,Z) of orthogonal Latin squares of order 10 that refine one fixed template T, up to the automorphism group of T that keeps the third frequency square F2 fixed.
 * T is three 10x10 binary frequency squares (F0, F1, F2), read from a text file or from a record of templates.bin.
 *
 * Roles:  A = Q (SAT square 0, frequency square F0), B = Z (SAT square 1, frequency square F1), square 2 = P is the auxiliary square of the Myrvold orthogonality
 * encoding. F2 is never searched as a square: only its two relational lines of Pi4 are encoded (lvar), as a necessary condition on (Q,Z).
 *
 * Refinement: symbols 0..1 are "relational", symbols 2..9 "non-relational". A square refines T when the class of the symbol in every cell matches the
 * template bit of that cell. A refining square is ten disjoint candidate lines, one per symbol.
 *
 * Pipeline
 *   1. Read T and compute Aut(T) with nauty (automorphisms.cpp). Only elements that fix F2 are kept: Q and Z are searched, F2 is not, so an element that
 *      moves F2 onto F0 or F1 does not map the search space to itself. What remains: row/column permutations, transpose, and the swap of Q and Z (F0 <-> F1).
 *   2. Build the CNF: Latin squares Q, Z, P, orthogonality, the template constraints, the two Pi4 lines and the static lex-leader clauses of Aut(T).
 *   3. CaDiCaL enumerates Q only so DynamicAOnlyPolicy prunes partial Q's and hands each complete Q to the refinement step (partial_solution_refinement.cpp),
 *      which enumerates every compatible Z.
 *   4. Each (Q,Z) pair goes through pairLevelAccept() before it is written.
 *
 * Symmetry breaking
 *   An element g of Aut(T) maps refining pairs to refining pairs. To keep one pair per orbit, (Q,Z) must be <= its image under g in canonical order, Q compared before Z.
 *   The image is renormalized by the symbol relabeling sigma_g that restores the pinned row-0 labels:
 *
 *       sigma_g( Q[ srcRow0[c] ] ) = row0LabelA[c]     for c = 0..9
 *
 *   Only then do the two sides lie in the same slice of the search space. Three places apply this:
 *   - CNF: elements whose sigma_g is constant, i.e. that fix row 0 setwise without transposing. These include square-swapping elements, since the CNF contains Z.
 *   - DynamicAOnlyPolicy: the remaining elements that do not swap squares. sigma_g depends on Q and is available once the source line of Q is
 *     assigned; before that the element is skipped. Z is not observed, so only Q is compared.
 *   - pairLevelAccept(): every non-identity element, on the finished (Q,Z) pairs. This covers what the layers above cannot: elements that swap
 *     the squares, and elements that fix Q but move Z.
 *
 *   Completeness: the guarantee is for pairs that also carry the two Pi4 lines, since those are the pairs the CNF can produce. The refinement step lists every
 *   mate Z of an accepted Q, including mates without Pi4 lines; those extra pairs are still written, but the pair filter may drop some of them.
 * =============================================================================
 */
#include <array>
#include <fstream>
#include <vector>
#include <utility>
#include <string>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <cstdlib>
#include <chrono>
#include <algorithm>
#include <cmath>
#include <atomic>
#include <thread>
#include <iomanip>
#include <memory>
#include <cstring>
#include <sstream>
#include <filesystem>
#include <unordered_set>
#include <tuple>
#include <cstdio>
#include <unistd.h>
#include <fcntl.h>

#include "cadical.hpp"
#include "proofsizetracer.hpp"
#include "exhaustive.hpp"

// nauty must be included at global scope before automorphisms.cpp is pulled into its namespace below.
#include "nauty.h"
#include "nausparse.h"

// automorphisms.cpp computes Aut(T) for the concrete binary template.
namespace TemplateAutoNS {
#define main template_automorphisms_disabled_main
#include "automorphisms.cpp"
#undef main
}

using namespace std;

// ---- Build configuration (each can be overridden with -D) ----
#ifndef ISCLUSTER
#define ISCLUSTER 1
#endif
// Refinement step (see partial_solution_refinement.cpp): 0 = custom exact cover, 1 = exact cover as a SAT instance.
#ifndef SATREFINEMENT
#define SATREFINEMENT 0
#endif
// 0 = none, 1 = one DRAT proof per cube solve, 2 = internal LRAT checking (checkproof) + DRAT proof size (ProofSizeTracer) per cube
#ifndef WRITE_PROOFS
#define WRITE_PROOFS 0
#endif
// log automorphism-justified blocks to dynamic_clauses_<ID>.bin
#ifndef WRITE_DYNAMIC_CLAUSES
#define WRITE_DYNAMIC_CLAUSES 0
#endif
// 0/1: in cubed runs (--r), write one report per solved cube to <output dir>/cube-<i>_report.log (cube literals, result, timings, solver and policy counters)
#ifndef WRITE_CUBE_REPORTS
#define WRITE_CUBE_REPORTS 0
#endif

constexpr int order = 10;

// ---- Template type 4^2 2^3 (odd relation) ----
// Parallel classes: Pi0 = rows (4 relational), Pi1 = cols (4 relational), Pi2 = Q's symbols, Pi3 = Z's symbols, Pi4 = third frequency square.
// Q and Z (2-MOLS) are the squares we search for, so each has NUM_REL_SYMS = 2 relational symbols (symbols 0,1).
// The third frequency square (Pi4) is never searched as a square: only its 2 relational lines are encoded in the SAT step (see encodePi4RelationalLines).
constexpr int latin_squares    = 3;  // SAT squares: Q (0), Z (1), P (2, auxiliary square of the orthogonality encoding)
constexpr int NUM_FREQ_SQUARES = 3;  // frequency squares stored per template in templates.bin
constexpr int NUM_REL_SYMS     = 2;  // lambda of Q, Z (and of the third square) = 2
constexpr int NUM_REL_ROWCOLS  = 4;  // lambda of rows and columns = 4 (rows/cols 0..3 are relational)
constexpr int NUM_PI4_LINES    = 2;  // relational lines of Pi4

static int TEMPLATE_ID = -1; // Record of the template in templates.bin, or -1 if it was read from a text file

#if ISCLUSTER == 1
static const string project_dir = string(getenv("HOME") ? getenv("HOME") : ".") + "/projects/def-stevens/mo13";
static const string default_binary_file = project_dir + "/Refinement-with-Candidate-Lines-in-Odd-Relation/templates.bin";
static const string default_march_cu_path = project_dir + "/CnC/march_cu/march_cu";
static const string scratch_dir = string(getenv("SCRATCH") ? getenv("SCRATCH") : project_dir);
#else
static const string project_dir = ".";
static const string default_binary_file = project_dir + "/templates.bin";
static const string default_march_cu_path = project_dir + "/../CnC-master/march_cu/march_cu";
static const string scratch_dir = project_dir;
#endif

#define ORDER_DEFINED
#include "partial_solution_refinement.cpp"
#undef ORDER_DEFINED

// ---------------------------------------------------------------------------
// Cell and variable indexing
// ---------------------------------------------------------------------------
static constexpr int NCELLS = order * order;
array<pair<int8_t, int8_t>, NCELLS> canonicalCells{};  // canonical index -> (row, col)
static array<uint8_t, NCELLS> g_canonPoint{};          // canonical index -> flat cell
static array<uint8_t, NCELLS> g_pointCanon{};          // flat cell -> canonical index (inverse of g_canonPoint)

// ---------------------------------------------------------------------------
// Variable layout (projection for cube splitting)
//
// The CNF has five blocks of variables: A (Q), B (Z), P (auxiliary), and the two Pi4 line blocks (together "C", 200 variables).
// march_cu's -m M branches only on variables 1..M, so the blocks to cube on are placed first and M is their total size.
//   --cube-vars A    -> A, B, C, P   (default; identical to the original layout)
//   --cube-vars B    -> B, A, C, P
//   --cube-vars AB   -> A, B, C, P   with M = 2000
//   --cube-vars ABC  -> A, B, C, P   with M = 2200
//   etc. P (orthogonality auxiliary) is never cubed on, it is always last.
// Selected blocks keep the relative order A, B, C; the unselected ones follow in the order A, B, C, P.
//
// NOTE: only A is observed by the propagator. Cubing on anything other than A alone can lead to the same A appearing in several cubes (with different B / C witnesses),
// so the A counts and the written pairs are then NOT comparable with an A-only run (duplicates). Timing balance is still meaningful.
// ---------------------------------------------------------------------------
static constexpr int NUM_VARS_TOTAL = latin_squares * order * order * order + NUM_PI4_LINES * order * order;   // 3200
static int g_sqBase[latin_squares] = {0, order * order * order, 2 * order * order * order};   // 0-based offset of each square block
static int g_lineBase = latin_squares * order * order * order;                                  // 0-based offset of the C block
static int g_cubeMaxVar = order * order * order;                                               // march_cu -m value
static string g_cubeVarsTag = "A";

static void setupVariableLayout(const string& cubeVars) {
	bool want[3] = {false, false, false};   // A, B, C
	for (char ch : cubeVars) {
		if (ch == 'A' || ch == 'a') want[0] = true;
		else if (ch == 'B' || ch == 'b') want[1] = true;
		else if (ch == 'C' || ch == 'c') want[2] = true;
		else { cerr << "Bad --cube-vars '" << cubeVars << "' (use letters from A, B, C)\n"; exit(1); }
	}
	if (!want[0] && !want[1] && !want[2]) { cerr << "--cube-vars must select at least one of A, B, C\n"; exit(1); }

	g_cubeVarsTag.clear();
	for (int k = 0; k < 3; ++k) if (want[k]) g_cubeVarsTag.push_back("ABC"[k]);

	const int sqSize = order * order * order, cSize = NUM_PI4_LINES * order * order;
	int next = 0;
	g_cubeMaxVar = 0;
	auto place = [&](int block) {   // 0 = A, 1 = B, 2 = C, 3 = P
		if (block == 2) { g_lineBase = next; next += cSize; }
		else if (block == 0) { g_sqBase[0] = next; next += sqSize; }
		else if (block == 1) { g_sqBase[1] = next; next += sqSize; }
		else { g_sqBase[2] = next; next += sqSize; }
	};
	for (int k = 0; k < 3; ++k) if (want[k]) place(k);
	g_cubeMaxVar = next;
	for (int k = 0; k < 3; ++k) if (!want[k]) place(k);
	place(3);
	if (next != NUM_VARS_TOTAL) { cerr << "Internal error: variable layout covers " << next << " variables\n"; exit(1); }
}

// A variable (absolute index) -> flat cell and symbol; filled for A's range only by buildCanonicalOrder()
static array<uint8_t, NUM_VARS_TOTAL + 1> g_varPoint{};
static array<int8_t,  NUM_VARS_TOTAL + 1> g_varSym{};

// True iff `variable` (1-based) is one of A's order^3 variables
static inline bool isAVar(int variable) {
	return (unsigned)(variable - 1 - g_sqBase[0]) < (unsigned)(order * order * order);
}

// Canonical order: first column, then the rest of row 0, then the interior row by row
static void buildCanonicalOrder() {
	int idx = 0;
	for (int r = 0; r < order; ++r) canonicalCells[idx++] = {(int8_t)r, (int8_t)0};
	for (int c = 1; c < order; ++c) canonicalCells[idx++] = {(int8_t)0, (int8_t)c};
	for (int r = 1; r < order; ++r)
		for (int c = 1; c < order; ++c)
			canonicalCells[idx++] = {(int8_t)r, (int8_t)c};
	if (idx != NCELLS) {
		cerr << "Internal error: buildCanonicalOrder filled " << idx << " cells, expected " << NCELLS << "\n";
		exit(1);
	}

	for (int i = 0; i < NCELLS; ++i) {
		auto [r, c] = canonicalCells[i];
		g_canonPoint[i] = (uint8_t)(r * order + c);
		g_pointCanon[r * order + c] = (uint8_t)i;
	}

	// A's variables start at g_sqBase[0] + 1 (set by setupVariableLayout(), which must run first)
	for (int i = 0; i < order * order * order; ++i) {
		const int v = g_sqBase[0] + i + 1;
		g_varSym[v]   = (int8_t)(i % order);
		g_varPoint[v] = (uint8_t)(i / order);   // r*order + c
	}
}

// One-hot SAT variable "square sq holds symbol s at (r,c)". sq: 0 = A (= Q), 1 = B (= Z), 2 = auxiliary square P.
// The block offsets come from setupVariableLayout(); with the default layout A is variables 1 ... order^3.
inline int var(int sq, int r, int c, int s) {
	return g_sqBase[sq] + r * order * order + c * order + s + 1;
}

// Line-membership variables for the two relational lines of Pi4 (the third frequency square), a block of 200 variables:
//   lvar(k, r, c) = "cell (r,c) lies on relational line k of Pi4", k in {0,1}
inline int lvar(int k, int r, int c) {
	return g_lineBase + k * order * order + r * order + c + 1;
}

// Class of a symbol: 0 for the relational symbols 0..NUM_REL_SYMS-1, 1 for the non-relational ones.
static inline int symClass(int s) { return s < NUM_REL_SYMS ? 0 : 1; }

// ---------------------------------------------------------------------------
// Template
// ---------------------------------------------------------------------------
// TEMPLATE_F[0], TEMPLATE_F[1]: 1 iff the symbol of Q, Z at (r,c) is relational. TEMPLATE_F[2]: 1 iff (r,c) lies on a relational line of Pi4.
static int TEMPLATE_F[NUM_FREQ_SQUARES][order][order]{};

// Checks the type 4^2 2^3 structure of whatever is in TEMPLATE_F, whichever reader filled it.
static bool validateTemplate() {
	for (int sq = 0; sq < NUM_FREQ_SQUARES; ++sq) {
		for (int r = 0; r < order; ++r) {
			int ones = 0;
			for (int c = 0; c < order; ++c) ones += TEMPLATE_F[sq][r][c];
			if (ones != NUM_REL_SYMS) {
				cerr << "F" << sq << " row " << r << " has " << ones
					 << " ones; expected " << NUM_REL_SYMS << ".\n";
				return false;
			}
		}
		for (int c = 0; c < order; ++c) {
			int ones = 0;
			for (int r = 0; r < order; ++r) ones += TEMPLATE_F[sq][r][c];
			if (ones != NUM_REL_SYMS) {
				cerr << "F" << sq << " column " << c << " has " << ones
					 << " ones; expected " << NUM_REL_SYMS << ".\n";
				return false;
			}
		}
	}

	// Odd relation: [row<4] + [col<4] + F0 + F1 + F2 must be odd at every cell, the parity the Gill clauses enforce. A template that fails it is not an odd-relation template
	// (most likely a mis-read record), and running it would just report "no solution" for something that was never meant to be searched, so it is rejected (as in the 4444 code).
	int n_w1 = 0, n_w3 = 0, n_w5 = 0;
	for (int r = 0; r < order; ++r)
		for (int c = 0; c < order; ++c) {
			int weight = (r < NUM_REL_ROWCOLS ? 1 : 0) + (c < NUM_REL_ROWCOLS ? 1 : 0)
					   + TEMPLATE_F[0][r][c] + TEMPLATE_F[1][r][c] + TEMPLATE_F[2][r][c];
			if (weight % 2 == 0) {
				cerr << "Template parity check failed at (" << r << "," << c << "): the point lies on an even number (" << weight << ") of relational lines.\n";
				return false;
			}
			if (weight == 1) ++n_w1; else if (weight == 3) ++n_w3; else ++n_w5;
		}

	// Counting incidences of the 14 relational lines of a relation in a plane of order 10 gives exactly 4 points of weight 5, 12 of weight 3 and 84 of weight 1
	// (and then the candidate-line weight constraints are consequences). Only a warning: a template that differs is simply not realisable, the search will say so.
	if (n_w5 != 4 || n_w3 != 12 || n_w1 != 84)
		cerr << "WARNING: point weights are " << n_w1 << "x1, " << n_w3 << "x3, " << n_w5 << "x5; a relation of type 4^2 2^3 needs 84x1, 12x3, 4x5.\n";
	return true;
}

// Reads record `template_id` of the packed template file: NUM_FREQ_SQUARES * 100 bits padded to whole bytes (3 * 100 = 300 bits -> 38 bytes), square 0, 1, 2 in order,
// rows top to bottom, LSB of each byte first.
static bool readTemplateBinary(const string& binary_path, int template_id) {
	if (template_id < 0) {
		cerr << "Invalid template ID: " << template_id << "\n";
		return false;
	}

	ifstream in(binary_path, ios::binary);
	if (!in) {
		cerr << "Cannot open binary template file: " << binary_path << "\n";
		return false;
	}

	constexpr int bits_per_template = NUM_FREQ_SQUARES * order * order;
	constexpr streamoff block_size = (bits_per_template + 7) / 8;
	in.seekg((streamoff)template_id * block_size);
	if (!in) {
		cerr << "Invalid template ID or seek error (id=" << template_id << ").\n";
		return false;
	}

	unsigned char buffer[block_size];
	in.read(reinterpret_cast<char*>(buffer), block_size);
	if (in.gcount() != block_size) {
		cerr << "Could not read a full template block for id " << template_id
			 << " from " << binary_path << " (got " << in.gcount() << " of "
			 << block_size << " bytes).\n";
		return false;
	}

	int bit_index = 0;
	for (int sq = 0; sq < NUM_FREQ_SQUARES; ++sq)
		for (int r = 0; r < order; ++r)
			for (int c = 0; c < order; ++c) {
				int byte_idx = bit_index / 8;
				int bit_pos  = bit_index % 8;
				TEMPLATE_F[sq][r][c] = (buffer[byte_idx] >> bit_pos) & 1;
				++bit_index;
			}

	return validateTemplate();
}

// Reads the template from a text file: 3 * 10 nonblank rows of 10 bits, F0 first.
static bool readTemplateFile(const string& path) {
	ifstream in(path);
	if (!in) {
		cerr << "Cannot open template: " << path << "\n";
		return false;
	}

	vector<string> rows;
	string line;
	while (getline(in, line)) {
		string bits;
		for (char ch : line)
			if (ch == '0' || ch == '1') bits.push_back(ch);
		if (bits.empty()) continue;
		if ((int)bits.size() != order) {
			cerr << "Malformed template row: expected " << order
				 << " bits, got " << bits.size() << "\n";
			return false;
		}
		rows.push_back(bits);
	}

	if ((int)rows.size() != NUM_FREQ_SQUARES * order) {
		cerr << "Template must contain exactly " << NUM_FREQ_SQUARES * order
			 << " nonblank 10-bit rows; got " << rows.size() << "\n";
		return false;
	}

	for (int sq = 0; sq < NUM_FREQ_SQUARES; ++sq)
		for (int r = 0; r < order; ++r)
			for (int c = 0; c < order; ++c)
				TEMPLATE_F[sq][r][c] = rows[sq * order + r][c] - '0';

	return validateTemplate();
}

// Creates and returns <scratch_dir>/template_<ID or file stem>.
static string makeOutputDir(bool from_binary, int template_id, const string& template_path) {
	ostringstream name;
	if (from_binary) {
		name << "template_" << std::setw(4) << std::setfill('0') << template_id;
	} else {
		std::filesystem::path p(template_path);
		string stem = p.stem().string();
		name << "template_" << (stem.empty() ? string("adhoc") : stem);
	}
	std::filesystem::path dir = std::filesystem::path(scratch_dir) / name.str();
	std::error_code ec;
	std::filesystem::create_directories(dir, ec);
	if (ec)
		cerr << "WARNING: failed to create output directory " << dir.string() << ": " << ec.message() << "\n";
	return dir.string();
}

// Labels pinned in row 0 of square sq (0 = Q, 1 = Z): walking the columns left to right, relational cells get 0,1 and non-relational cells 2..9.
// This fixes the class-preserving symbol relabeling, so every square the solver produces carries these labels.
static void buildRow0Labels(int sq, array<int8_t, 10>& labels) {
	int rel = 0, non = NUM_REL_SYMS;
	for (int c = 0; c < order; ++c)
		labels[c] = (int8_t)(TEMPLATE_F[sq][0][c] ? rel++ : non++);
	if (rel != NUM_REL_SYMS || non != order) {
		cerr << "FATAL: row 0 of square " << sq << " is not of type 4^2 2^3.\n";
		exit(1);
	}
}

// The refinement constraints for the current template (Q = square 0, Z = square 1).
static void encodeTemplateConstraints(CaDiCaL::Solver& solver) {
	// Symbol class must match the template bit.
	for (int sq = 0; sq < 2; ++sq)
		for (int r = 0; r < order; ++r)
			for (int c = 0; c < order; ++c) {
				if (TEMPLATE_F[sq][r][c]) {
					for (int s = NUM_REL_SYMS; s < order; ++s)
						solver.clause({-var(sq, r, c, s)});
				} else {
					for (int s = 0; s < NUM_REL_SYMS; ++s)
						solver.clause({-var(sq, r, c, s)});
				}
			}

	// Gill encoding (parity constraint). Odd relation of type 4^2 2^3: every point lies on an ODD number of relational lines.
	// Point (i,j) with Q symbol s, Z symbol t lies on: row i (relational if i<4), column j (if j<4), the Q-line s (if s<2), the Z-line t (if t<2),
	// and a relational line of Pi4 iff the third frequency square has a 1 at (i,j). Forbid the combinations giving an even weight.
	for (int i = 0; i < order; ++i) {
		int ri = (i < NUM_REL_ROWCOLS) ? 1 : 0;
		for (int j = 0; j < order; ++j) {
			int rj = (j < NUM_REL_ROWCOLS) ? 1 : 0;
			int rf = TEMPLATE_F[2][i][j];
			for (int s = 0; s < order; ++s) {
				int rs = (s < NUM_REL_SYMS) ? 1 : 0;
				for (int t = 0; t < order; ++t) {
					int rt = (t < NUM_REL_SYMS) ? 1 : 0;
					if ((ri + rj + rs + rt + rf) % 2 == 0)
						solver.clause({-var(0, i, j, s), -var(1, i, j, t)});
				}
			}
		}
	}

	// Pin row 0 of Q and Z to their normal form (see buildRow0Labels).
	for (int sq = 0; sq < 2; ++sq) {
		array<int8_t, 10> labels{};
		buildRow0Labels(sq, labels);
		for (int col = 0; col < order; ++col)
			solver.clause({var(sq, 0, col, labels[col])});
	}
}

// ---------------------------------------------------------------------------
// Statistics
// ---------------------------------------------------------------------------
static long long g_raw_solutions_seen = 0;   // complete A squares that passed the full minimality check

static std::atomic<bool> g_search_running{false};

// DynamicAOnlyPolicy counters. Atomic because the heartbeat thread reads them while the search runs.
static std::atomic<long long> g_a_partial_calls{0};
static std::atomic<long long> g_a_partial_rejects{0};
static std::atomic<long long> g_a_full_models{0};
static std::atomic<long long> g_a_full_rejects{0};
static std::atomic<long long> g_a_sent_to_refinement{0};
static std::atomic<long long> g_a_symmetry_rejects{0};
static std::atomic<long long> g_a_bfeas_rejects{0};
static std::atomic<long long> g_a_bfeas_ns{0};
static std::atomic<long long> g_a_clauses_minimized{0};
static std::atomic<long long> g_a_clause_lits_before{0};
static std::atomic<long long> g_a_clause_lits_after{0};
static std::atomic<long long> g_a_notify_calls{0};   // calls of notify_assignment(), by far the hottest entry point
static std::atomic<long long> g_a_prefix_sum{0};     // known prefix length, summed over is_partial_solution() calls
static std::atomic<long long> g_pair_swap_rejects{0};
static std::atomic<long long> g_pair_stab_rejects{0};

static inline void bump(std::atomic<long long>& a, long long n = 1) {
	a.store(a.load(std::memory_order_relaxed) + n, std::memory_order_relaxed);
}

#if TRACK_TIME == 1
static std::atomic<long long> g_a_is_partial_ns{0};
static std::atomic<long long> g_a_minimize_ns{0};
static std::atomic<long long> g_a_operator_ns{0};

struct ScopedTimeAdd {
	std::atomic<long long>* acc;
	chrono::steady_clock::time_point t0;
	explicit ScopedTimeAdd(std::atomic<long long>* a) : acc(a), t0(chrono::steady_clock::now()) {}
	~ScopedTimeAdd() {
		acc->fetch_add(chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now() - t0).count(), std::memory_order_relaxed);
	}
};
#define DYN_TIME_SCOPE(acc) ScopedTimeAdd _dyn_time_scope(&(acc))
#else
#define DYN_TIME_SCOPE(acc) ((void)0)
#endif

// One-line progress report
static void printHeartbeat(std::ostream& os) {
	os << "[dyn] calls=" << g_a_partial_calls.load(std::memory_order_relaxed)
	   << " rejects=" << g_a_partial_rejects.load(std::memory_order_relaxed)
	   << " (sym=" << g_a_symmetry_rejects.load(std::memory_order_relaxed)
	   << " bfeas=" << g_a_bfeas_rejects.load(std::memory_order_relaxed) << ")"
	   << " full_models=" << g_a_full_models.load(std::memory_order_relaxed)
	   << " full_rejects=" << g_a_full_rejects.load(std::memory_order_relaxed)
	   << " sent=" << g_a_sent_to_refinement.load(std::memory_order_relaxed)
	   << " notify=" << g_a_notify_calls.load(std::memory_order_relaxed)
	   << " bfeas_time=" << (g_a_bfeas_ns.load(std::memory_order_relaxed) / 1e9) << "s"
#if TRACK_TIME == 1
	   << " is_partial_time=" << (g_a_is_partial_ns.load(std::memory_order_relaxed) / 1e9) << "s"
	   << " operator_time=" << (g_a_operator_ns.load(std::memory_order_relaxed) / 1e9) << "s"
#endif
	   << "\n";
}

static void printRejectionSummary(std::ostream& os) {
	os << "\n----- Rejection sources -----\n";
	os << "  symmetry (non-minimal A):     " << g_a_symmetry_rejects.load(std::memory_order_relaxed) << "\n";
	os << "  B-infeasible (no cover left): " << g_a_bfeas_rejects.load(std::memory_order_relaxed) << "\n";
	os << "  B-feasibility check time:     " << (g_a_bfeas_ns.load(std::memory_order_relaxed) / 1e9) << "s\n";
	long long n = g_a_clauses_minimized.load(std::memory_order_relaxed);
	long long b = g_a_clause_lits_before.load(std::memory_order_relaxed);
	long long a = g_a_clause_lits_after.load(std::memory_order_relaxed);
	os << "  blocking clauses minimized:   " << n;
	if (n) os << "  (" << ((double)b / n) << " -> " << ((double)a / n) << " literals)";
	os << "\n";
	os << "  pair-level rejects (swap):    " << g_pair_swap_rejects.load(std::memory_order_relaxed) << "\n";
	os << "  pair-level rejects (A-stab):  " << g_pair_stab_rejects.load(std::memory_order_relaxed) << "\n";
	os << "  pairs examined by filter:     " << g_pair_filter_examined << "\n";
	os << "notify_assignment calls: " << g_a_notify_calls.load(std::memory_order_relaxed) << "\n";
}

// Prints a progress line every interval_s seconds while g_search_running is set.
static void searchHeartbeat(double interval_s = 10.0) {
	using namespace std::chrono;
	auto last = steady_clock::now();
	while (g_search_running.load(std::memory_order_relaxed)) {
		std::this_thread::sleep_for(milliseconds(100));   // short sleeps so the thread stops promptly when the search ends
		if (!g_search_running.load(std::memory_order_relaxed)) break;
		if (duration<double>(steady_clock::now() - last).count() < interval_s) continue;
		last = steady_clock::now();
		printHeartbeat(cerr);
		cerr.flush();
	}
}

// ---------------------------------------------------------------------------
// Aut(T)
// ---------------------------------------------------------------------------

// A symmetry of the pair representation, as a map from output cells to source cells: with `transpose`, output (r,c) reads source (rowMap[c], colMap[r]); otherwise (rowMap[r], colMap[c])
// With `swapSquares`, output A and B read from source B and A. mappedCell[i] caches the source flat cell read by canonical output cell i.
// Every Generator preserves the template, so it maps refinements to refinements.
struct Generator {
	bool transpose = false;
	bool swapSquares = false;
	array<int8_t, 10> rowMap;
	array<int8_t, 10> colMap;
	std::array<uint8_t, NCELLS> mappedCell{};
};

static inline int mappedFlatCell(const Generator& g, int outR, int outC) {
	int r0 = g.transpose ? g.rowMap[outC] : g.rowMap[outR];
	int c0 = g.transpose ? g.colMap[outR] : g.colMap[outC];
	return r0 * order + c0;
}

static void fillMappedCell(Generator& g) {
	for (int idx = 0; idx < NCELLS; ++idx) {
		auto [r, c] = canonicalCells[idx];
		g.mappedCell[idx] = static_cast<uint8_t>(mappedFlatCell(g, r, c));
	}
}

// An element of Aut(T) as decoded from nauty: source -> destination maps
struct TemplateAuto {
	bool transpose = false;
	bool swap_squares = false;
	array<int, 10> row_dest{};
	array<int, 10> col_dest{};
};

static vector<TemplateAuto> g_template_auts;   // the full verified group, identity included
static constexpr size_t MAX_TEMPLATE_AUT_GROUP = 200000;

// The automorphism module also lets nauty permute all three frequency squares. Q and Z are searched but F2 is not (only its two relational lines are encoded),
// so only elements with F2 -> F2 are symmetries of the search; the module's partition is told to keep F2 fixed, which leaves identity or the swap F0 <-> F1.
static TemplateAuto fromDecodedTemplateAuto(const TemplateAutoNS::DecodedTemplateAuto& d) {
	if (d.sq_dest[2] != 2 || d.sq_dest[0] + d.sq_dest[1] != 1 || d.sq_dest[0] < 0 || d.sq_dest[0] > 1) {
		cerr << "FATAL: template automorphism moves the third frequency square F2; the automorphism partition must keep it fixed.\n";
		exit(1);
	}
	TemplateAuto a;
	a.transpose = d.transpose;
	a.swap_squares = (d.sq_dest[0] == 1);   // F0 <-> F1, i.e. Q <-> Z
	a.row_dest = d.row_dest;
	a.col_dest = d.col_dest;
	return a;
}

// Inverts a permutation of 0..9; exits if p is not one
template <typename T>
static void inversePermutation10(const array<int, 10>& p, array<T, 10>& inv) {
	array<char, 10> seen{};
	for (int i = 0; i < 10; ++i) {
		if (p[i] < 0 || p[i] >= 10 || seen[p[i]]) {
			cerr << "FATAL: malformed template automorphism.\n";
			exit(1);
		}
		inv[p[i]] = static_cast<T>(i);
		seen[p[i]] = 1;
	}
}

static bool templateAutoIsIdentity(const TemplateAuto& a) {
	if (a.transpose || a.swap_squares) return false;
	for (int i = 0; i < 10; ++i)
		if (a.row_dest[i] != i || a.col_dest[i] != i) return false;
	return true;
}

// Checks directly against the binary matrices that `a` maps T to itself
static bool preservesTemplate(const TemplateAuto& a) {
	array<int, 10> row_inv{}, col_inv{};
	inversePermutation10(a.row_dest, row_inv);
	inversePermutation10(a.col_dest, col_inv);

	for (int r = 0; r < order; ++r)
		for (int c = 0; c < order; ++c) {
			int sr, sc;
			if (!a.transpose) {
				sr = row_inv[r];
				sc = col_inv[c];
			} else {
				sr = row_inv[c];
				sc = col_inv[r];
			}

			int source0 = a.swap_squares ? 1 : 0;
			int source1 = a.swap_squares ? 0 : 1;
			if (TEMPLATE_F[0][r][c] != TEMPLATE_F[source0][sr][sc] ||
				TEMPLATE_F[1][r][c] != TEMPLATE_F[source1][sr][sc] ||
				TEMPLATE_F[2][r][c] != TEMPLATE_F[2][sr][sc])   // F2 is never exchanged with another square
				return false;
		}
	return true;
}

// Generators map output cells to source cells, while the decoded automorphism stores source -> destination, so the permutations are inverted
static Generator templateAutoAsGenerator(const TemplateAuto& a) {
	Generator g;
	g.transpose = a.transpose;
	g.swapSquares = a.swap_squares;
	inversePermutation10(a.row_dest, g.rowMap);
	inversePermutation10(a.col_dest, g.colMap);
	fillMappedCell(g);
	return g;
}

// Computes the part of Aut(T) that fixes F2 with nauty into g_template_auts. `text_path` is the template's text file, or empty if it came from templates.bin.
// The automorphism module parses the template with its own reader and the two results are cross-checked.
static void loadTemplateAutomorphisms(const string& text_path, const string& binary_path, int template_id) {
	TemplateAutoNS::Template F;
	const bool read_ok = text_path.empty() ? TemplateAutoNS::read_template_binary(binary_path, template_id, F) : TemplateAutoNS::read_template(text_path, F);
	if (!read_ok) {
		cerr << "FATAL: automorphism reader rejected template.\n";
		exit(1);
	}

	for (int sq = 0; sq < NUM_FREQ_SQUARES; ++sq)
		for (int r = 0; r < order; ++r)
			for (int c = 0; c < order; ++c)
				if (F[sq][r][c] != TEMPLATE_F[sq][r][c]) {
					cerr << "FATAL: template readers disagree.\n";
					exit(1);
				}

	array<int, TemplateAutoNS::NUM_SQ> lambdas{};
	for (int sq = 0; sq < NUM_FREQ_SQUARES; ++sq) {
		const string name = "F" + to_string(sq);
		if (!TemplateAutoNS::detect_lambda(F[sq], name.c_str(), lambdas[sq]) || lambdas[sq] != NUM_REL_SYMS) {
			cerr << "FATAL: template is not type 4^2 2^3.\n";
			exit(1);
		}
	}

	TemplateAutoNS::BuiltGraph graph = TemplateAutoNS::build_graph(F);
	int lab[TemplateAutoNS::N_NAUTY], ptn[TemplateAutoNS::N_NAUTY], orbits[TemplateAutoNS::N_NAUTY];
	TemplateAutoNS::build_partition(NUM_REL_ROWCOLS, NUM_REL_ROWCOLS, lambdas, lab, ptn, /*fix_last_square=*/true);

	DEFAULTOPTIONS_SPARSEGRAPH(options);
	options.getcanon = TRUE;
	options.defaultptn = FALSE;
	options.writeautoms = FALSE;
	options.writemarkers = FALSE;
	options.userautomproc = TemplateAutoNS::userautomproc;

	statsblk stats;
	sparsegraph canon_sg;
	SG_INIT(canon_sg);
	TemplateAutoNS::g_generators.clear();
	sparsenauty(&graph.sg, lab, ptn, orbits, &options, &stats, &canon_sg);

	if (stats.grpsize2 != 0) {
		cerr << "FATAL: template automorphism group has a 10^k factor; refusing incomplete closure.\n";
		exit(1);
	}

	long long expected_order = static_cast<long long>(stats.grpsize1);
	vector<TemplateAutoNS::Perm> generators(TemplateAutoNS::g_generators.begin(), TemplateAutoNS::g_generators.end());
	vector<TemplateAutoNS::Perm> full_group = TemplateAutoNS::close_group(generators, graph, expected_order, MAX_TEMPLATE_AUT_GROUP);
	if (full_group.size() != static_cast<size_t>(expected_order)) {
		cerr << "FATAL: template automorphism group closure mismatch.\n";
		exit(1);
	}

	// Decode every element and verify it against the binary matrices, so neither nauty's encoding nor the decode convention is trusted alone.
	g_template_auts.clear();
	for (const TemplateAutoNS::Perm& p : full_group) {
		TemplateAuto a = fromDecodedTemplateAuto(TemplateAutoNS::decode(p));
		if (!preservesTemplate(a)) {
			cerr << "FATAL: decoded template automorphism failed direct verification.\n";
			exit(1);
		}
		g_template_auts.push_back(a);
	}

	cout << "Template Aut(T) order, F2 fixed (verified): " << g_template_auts.size() << "\n";
}

// ---------------------------------------------------------------------------
// CNF encoding
// ---------------------------------------------------------------------------
static int g_next_aux_var = 0;   // last auxiliary variable handed out; set in buildFormula()
static int newAuxVar() { return ++g_next_aux_var; }

// Enforces seq_a <=_lex seq_b. eq_t means "positions 0..t are all equal", so the first difference is forced to go in the right direction.
static void lexLeq(CaDiCaL::Solver& solver, const vector<vector<int>>& seq_a, const vector<vector<int>>& seq_b) {
	int n = (int)seq_a.size();
	int eq_prev = 0;

	for (int t = 0; t < n; ++t) {
		const vector<int>& a_cell = seq_a[t];
		const vector<int>& b_cell = seq_b[t];

		// if all earlier positions are equal, a must not exceed b here
		for (int s = 0; s < order; ++s)
			for (int s2 = 0; s2 < s; ++s2) {
				if (eq_prev)
					solver.clause({-eq_prev, -a_cell[s], -b_cell[s2]});
				else
					solver.clause({-a_cell[s], -b_cell[s2]});
			}

		if (t == n - 1) break;

		int eq_t = newAuxVar();
		if (eq_prev) solver.clause({-eq_t, eq_prev});

		for (int s = 0; s < order; ++s) {
			solver.clause({-eq_t, -a_cell[s], b_cell[s]});
			solver.clause({-eq_t, -b_cell[s], a_cell[s]});

			if (eq_prev)
				solver.clause({-eq_prev, -a_cell[s], -b_cell[s], eq_t});
			else
				solver.clause({-a_cell[s], -b_cell[s], eq_t});
		}

		eq_prev = eq_t;
	}
}

// Latin square axioms for square sq, with pairwise at-most-one clauses. For every (x, y) three families of at-least-one clauses are added:
//   clause1: cell (x,y) carries at least one symbol        -> {var(sq,x,y,z) | z}
//   clause2: row x uses symbol y in at least one column    -> {var(sq,x,z,y) | z}
//   clause3: col x uses symbol y in at least one row       -> {var(sq,z,x,y) | z}
// together with the pairwise exclusions of the cell, row and column groups.
void encodeLatinSquare(CaDiCaL::Solver& solver, int sq) {
	vector<int> clause1(order), clause2(order), clause3(order);

	for (int x = 0; x < order; ++x) {
		for (int y = 0; y < order; ++y) {
			for (int z = 0; z < order; ++z) {
				clause1[z] = var(sq, x, y, z); // cell (x,y) has symbol z
				clause2[z] = var(sq, x, z, y); // row x, col z, symbol y
				clause3[z] = var(sq, z, x, y); // row z, col x, symbol y

				for (int w = z + 1; w < order; ++w) {
					solver.clause({-var(sq, x, y, z), -var(sq, x, y, w)}); // AMO cell
					solver.clause({-var(sq, x, z, y), -var(sq, x, w, y)}); // AMO row
					solver.clause({-var(sq, z, x, y), -var(sq, w, x, y)}); // AMO col
				}
			}
			solver.clause(clause1);
			solver.clause(clause2);
			solver.clause(clause3);
		}
	}
}

// Myrvold orthogonality encoding. Uses the auxiliary square P (sq=2) to couple Q (sq=0) and Z (sq=1).
// For every i, i', j, k:   p = P[i'][j][k]   z = Z[i][j][i']   q = Q[i][j][k]
//   (z & p) -> q,   (z & q) -> p,   (p & q) -> z
void encodeOrthogonality(CaDiCaL::Solver& solver) {
	for (int i = 0; i < order; ++i)
		for (int ip = 0; ip < order; ++ip)
			for (int j = 0; j < order; ++j)
				for (int k = 0; k < order; ++k) {
					int p = var(2, ip, j, k);  // P[i'][j][k]
					int q = var(0, i,  j, k);  // Q[i][j][k]
					int z = var(1, i,  j, ip); // Z[i][j][i']

					solver.clause({-z, -p,  q});
					solver.clause({-z, -q,  p});
					solver.clause({-p, -q,  z});
				}
}

// Encoding of the two relational lines of Pi4 (third frequency square F2).
//
// For a refinement to a 5-net, the 20 cells with F2 = 1 must be partitioned into two lines l_0, l_1 of Pi4, each of which is orthogonal to every
// line of Pi0..Pi3, i.e. each is a common transversal of rows, columns, Q and Z (one cell per row, per column, and per symbol of Q and of Z).
// lvar(k,r,c) <=> cell (r,c) is on l_k.
//
//   * cells with F2 = 0 are on neither line; cells with F2 = 1 are on exactly one line
//   * line k has exactly one cell in every row and every column
//   * line k has at most one cell carrying symbol s of Q (and of Z), for every s (the line has exactly 10 cells, so at most one per symbol implies exactly one per symbol)
//   * symmetry: the two lines are interchangeable, so the first F2 cell (row-major) is put on l_0
void encodePi4RelationalLines(CaDiCaL::Solver& solver) {
	const auto& F2 = TEMPLATE_F[2];

	vector<pair<int,int>> cells; // cells with F2 = 1
	for (int r = 0; r < order; ++r)
		for (int c = 0; c < order; ++c)
			if (F2[r][c] == 1) cells.push_back({r, c});

	if ((int)cells.size() != NUM_PI4_LINES * order)
		cerr << "WARNING: third frequency square has " << cells.size() << " relational cells, expected " << NUM_PI4_LINES * order << "\n";

	for (int r = 0; r < order; ++r)
		for (int c = 0; c < order; ++c) {
			if (F2[r][c] == 0) {
				for (int k = 0; k < NUM_PI4_LINES; ++k)
					solver.clause({-lvar(k, r, c)});
			} else {
				solver.clause({lvar(0, r, c), lvar(1, r, c)});   // on at least one relational line
				solver.clause({-lvar(0, r, c), -lvar(1, r, c)}); // ... and at most one
			}
		}

	for (int k = 0; k < NUM_PI4_LINES; ++k) { // exactly one cell per row and per column
		for (int x = 0; x < order; ++x) {
			vector<int> row_alo(order), col_alo(order);
			for (int y = 0; y < order; ++y) {
				row_alo[y] = lvar(k, x, y);
				col_alo[y] = lvar(k, y, x);
				for (int w = y + 1; w < order; ++w) {
					solver.clause({-lvar(k, x, y), -lvar(k, x, w)}); // AMO in row x
					solver.clause({-lvar(k, y, x), -lvar(k, w, x)}); // AMO in column x
				}
			}
			solver.clause(row_alo);
			solver.clause(col_alo);
		}

		// orthogonal to every symbol line of Q (sq 0) and Z (sq 1): at most one cell of the line carries symbol s
		for (int sq = 0; sq < 2; ++sq)
			for (int s = 0; s < order; ++s)
				for (size_t a = 0; a < cells.size(); ++a)
					for (size_t b = a + 1; b < cells.size(); ++b) {
						auto [r1, c1] = cells[a];
						auto [r2, c2] = cells[b];
						if (r1 == r2 || c1 == c2) continue; // already excluded by the row/column constraints
						solver.clause({-lvar(k, r1, c1), -var(sq, r1, c1, s), -lvar(k, r2, c2), -var(sq, r2, c2, s)});
					}
	}

	if (!cells.empty())
		solver.clause({lvar(0, cells[0].first, cells[0].second)}); // symmetry breaking between l_0 and l_1
}

static vector<int> cellLits(int sq, int r, int c) {
	vector<int> lits(order);
	for (int s = 0; s < order; ++s)
		lits[s] = var(sq, r, c, s);
	return lits;
}

// Lex-leader clauses (A,B) <= sigma(g(A,B)) for the elements of Aut(T) whose renormalization sigma is constant, which are the non-transposing elements with row_inv[0] == 0 (they fix row 0 setwise). 
// For the others sigma depends on the assignment and is left to DynamicAOnlyPolicy and pairLevelAccept(). 
static void encodeTemplateAutomorphismSymmetry(CaDiCaL::Solver& solver) {
	array<int8_t, 10> row0Label[2];
	buildRow0Labels(0, row0Label[0]);
	buildRow0Labels(1, row0Label[1]);

	vector<vector<int>> original;
	original.reserve(2 * NCELLS);
	for (int sq = 0; sq < 2; ++sq)
		for (auto [r, c] : canonicalCells)
			original.push_back(cellLits(sq, r, c));

	size_t encoded = 0, skipped = 0;
	for (const TemplateAuto& a : g_template_auts) {
		if (templateAutoIsIdentity(a)) continue;

		array<int, 10> row_inv{}, col_inv{};
		inversePermutation10(a.row_dest, row_inv);
		inversePermutation10(a.col_dest, col_inv);

		if (a.transpose || row_inv[0] != 0) { ++skipped; continue; }

		// sigmaInv[sq][s] = the source symbol whose renormalized image is s. Image cell (0,c) of square sq reads source square src_sq at
		// (0, col_inv[c]), which is pinned to row0Label[src_sq][col_inv[c]], and must end up holding row0Label[sq][c].
		array<int8_t, 10> sigmaInv[2];
		bool ok = true;
		for (int sq = 0; sq < 2 && ok; ++sq) {
			sigmaInv[sq].fill((int8_t)-1);
			int src_sq = a.swap_squares ? 1 - sq : sq;
			for (int c = 0; c < order; ++c) {
				int srcVal = row0Label[src_sq][col_inv[c]];
				int dstVal = row0Label[sq][c];
				if (symClass(srcVal) != symClass(dstVal)) { ok = false; break; }
				sigmaInv[sq][dstVal] = (int8_t)srcVal;
			}
			for (int s = 0; s < order && ok; ++s)
				if (sigmaInv[sq][s] < 0) ok = false;
		}
		if (!ok) {
			cerr << "FATAL: static row-0 renormalization is not a class-preserving bijection.\n";
			exit(1);
		}

		vector<vector<int>> transformed;
		transformed.reserve(2 * NCELLS);
		for (int sq = 0; sq < 2; ++sq) {
			int src_sq = a.swap_squares ? 1 - sq : sq;
			for (auto [r, c] : canonicalCells) {
				int sr = row_inv[r], sc = col_inv[c];
				vector<int> lits(order);
				// "renormalized image at (r,c) equals s" is the literal "source cell holds sigma^{-1}(s)"
				for (int s = 0; s < order; ++s)
					lits[s] = var(src_sq, sr, sc, sigmaInv[sq][s]);
				transformed.push_back(std::move(lits));
			}
		}

		lexLeq(solver, original, transformed);
		++encoded;
	}

	cerr << "[setup] Static Aut(T) lex-leaders: " << encoded << " encoded, " << skipped << " deferred to dynamic pruning (assignment-dependent renormalization)\n";
}

// Assembles the CNF. Variable layout: [1, order^3] = Q (= A), then Z, then P, then the Pi4 line variables, then the auxiliary variables of the lex-leader clauses.
void buildFormula(CaDiCaL::Solver& solver) {
	const int total_vars = NUM_VARS_TOTAL;   // 3000 base + 200 line variables
	solver.declare_more_variables(total_vars);
	g_next_aux_var = total_vars;

	for (int sq = 0; sq < latin_squares; ++sq)
		encodeLatinSquare(solver, sq);
	encodeOrthogonality(solver);
	encodeTemplateConstraints(solver);
	encodePi4RelationalLines(solver);
	encodeTemplateAutomorphismSymmetry(solver);
}

// ---------------------------------------------------------------------------
// Generators for the dynamic (A-only) layer
// ---------------------------------------------------------------------------
static array<int8_t, 10> g_row0LabelA{};
static array<int8_t, 10> g_row0LabelB{};

// A non-swapping element whose renormalization sigma_g depends on A. Image cell (0,c) reads A at flat cell srcRow0[c], and sigma_g must send that value to g_row0LabelA[c]. 
// All ten srcRow0 cells lie in one row (or column, when transposing) of A, so sigma_g is known once that line is assigned.
struct AOnlyGen {
	Generator g;
	int autIdx = -1;               // position in g_template_auts; the element id used in dynamic_clauses_<ID>.bin
	array<uint8_t, 10> srcRow0{};
};

static vector<AOnlyGen> g_aOnlyGens;

static void setupAOnlyGenerators() {
	buildRow0Labels(0, g_row0LabelA);
	buildRow0Labels(1, g_row0LabelB);

	g_aOnlyGens.clear();
	size_t constant_sigma = 0;
	for (size_t ai = 0; ai < g_template_auts.size(); ++ai) {
		const TemplateAuto& a = g_template_auts[ai];
		// A square swap would make the image of A read from B, which is not observed here.
		if (templateAutoIsIdentity(a) || a.swap_squares) continue;

		AOnlyGen ag;
		ag.g = templateAutoAsGenerator(a);
		ag.autIdx = (int)ai;
		bool fixesRow0 = true;
		for (int c = 0; c < order; ++c) {
			int flat = mappedFlatCell(ag.g, 0, c);
			ag.srcRow0[c] = (uint8_t)flat;
			if (flat / order != 0) fixesRow0 = false;
		}

		// A constant sigma is already encoded in the CNF, so the dynamic scan could never reject on it.
		if (fixesRow0) { ++constant_sigma; continue; }
		g_aOnlyGens.push_back(ag);
	}

	cerr << "A-only dynamic generators: " << g_aOnlyGens.size() << " (" << constant_sigma << " more with a constant renormalization are in the CNF instead)\n";

	for (size_t i = 0; i < g_aOnlyGens.size(); ++i) {
		const AOnlyGen& ag = g_aOnlyGens[i];
		int movedCells = 0;
		for (int idx = 0; idx < NCELLS; ++idx) {
			auto [r, c] = canonicalCells[idx];
			if (ag.g.mappedCell[idx] != r * order + c) ++movedCells;
		}
		cerr << "  gen[" << i << "] transpose=" << (ag.g.transpose ? 1 : 0)
			 << " cells_moved=" << movedCells
			 << " sigma=runtime(needs " << (ag.g.transpose ? "column " : "row ")
			 << (ag.g.transpose ? (ag.srcRow0[0] % order) : (ag.srcRow0[0] / order)) << " of A)\n";
	}
}

// ---------------------------------------------------------------------------
// Pair-level symmetry filter
//
// Applies every non-identity element of Aut(T) to a finished (A,B) pair, by the lex-leader test in A-then-B order.
// It is needed because the SAT model's B is only an existential witness, not the B's the refinement step enumerates: 
// 		elements that swap the squares or that fix A while moving B can only be applied here.
//
// The leader satisfies (A,B) <= (A',B') for every element, hence A <= A' for every non-swapping one, so it is never discarded upstream.
//
// Both sides of a comparison must be row-0 normalized. buildPairSigma() makes the image so; normalizeRow0() does the same for the original, which the refinement engine does not guarantee for B.
// ---------------------------------------------------------------------------
struct PairGen {
	Generator g;
	array<uint8_t, 10> srcRow0{};  // flat source cell feeding image cell (0,c)
};

static vector<PairGen> g_pairGens;

static void setupPairGenerators() {
	g_pairGens.clear();
	for (const TemplateAuto& a : g_template_auts) {
		if (templateAutoIsIdentity(a)) continue;
		PairGen pg;
		pg.g = templateAutoAsGenerator(a);
		for (int c = 0; c < order; ++c)
			pg.srcRow0[c] = (uint8_t)mappedFlatCell(pg.g, 0, c);
		g_pairGens.push_back(pg);
	}
	cerr << "Pair-level Aut(T) elements: " << g_pairGens.size() << "\n";
}

// Builds the relabeling sigma that maps the values `src` holds at cells srcRow0[0..9] onto the pinned row-0 labels. With srcRow0 = row 0 itself this normalizes a square; 
// with srcRow0 = the cells feeding row 0 of an image it is sigma_g. Returns false if those values are not distinct.
static inline bool buildPairSigma(const uint8_t* src, const array<uint8_t, 10>& srcRow0, const array<int8_t, 10>& labels, array<int8_t, 10>& sigma) {
	sigma.fill((int8_t)-1);
	for (int c = 0; c < order; ++c) {
		int v = src[srcRow0[c]];
		if (v < 0 || v >= order || sigma[v] >= 0) return false;
		sigma[v] = labels[c];
	}
	return true;
}

// srcRow0 table of the identity map: cells (0,0)..(0,9).
static array<uint8_t, 10> g_row0Cells = [] {
	array<uint8_t, 10> a{};
	for (int c = 0; c < order; ++c) a[c] = (uint8_t)c;
	return a;
}();

// Relabels a grid into the row-0 normal form pinned by encodeTemplateConstraints(). A comes from the SAT symbols and is already normalized. 
// B comes from linesToGrid(), where a symbol is just the position of its line in the cover, so it must be normalized before it is compared with a normalized image.
static inline bool normalizeRow0(uint8_t X[NCELLS], const array<int8_t, 10>& labels) {
	array<int8_t, 10> sigma{};
	if (!buildPairSigma(X, g_row0Cells, labels, sigma)) return false;
	for (int p = 0; p < NCELLS; ++p) X[p] = (uint8_t)sigma[X[p]];
	return true;
}

// Returns true iff (A,B) is <= its renormalized image under every non-identity element of Aut(T).
static bool pairLevelAccept(const uint8_t Araw[NCELLS], const uint8_t Braw[NCELLS]) {
	uint8_t A[NCELLS], B[NCELLS];
	memcpy(A, Araw, NCELLS);
	memcpy(B, Braw, NCELLS);

	if (!normalizeRow0(A, g_row0LabelA) || !normalizeRow0(B, g_row0LabelB)) {
		cerr << "FATAL: pair from the refinement engine has a degenerate row 0.\n";
		exit(1);
	}

	// A is built from SAT symbols, so normalizing it must change nothing. If it does, the A-only layer compares against the wrong slice as well.
	if (memcmp(A, Araw, NCELLS) != 0) {
		cerr << "FATAL: A handed to the pair filter is not row-0 normalized.\n";
		exit(1);
	}

	array<int8_t, 10> sigmaA{}, sigmaB{};

	for (const PairGen& pg : g_pairGens) {
		const uint8_t* SA = pg.g.swapSquares ? B : A;  // supplies the image's A
		const uint8_t* SB = pg.g.swapSquares ? A : B;  // supplies the image's B

		if (!buildPairSigma(SA, pg.srcRow0, g_row0LabelA, sigmaA)) continue;
		if (!buildPairSigma(SB, pg.srcRow0, g_row0LabelB, sigmaB)) continue;

		// A first, then B, in canonical order
		int cmp = 0;
		for (int idx = 0; idx < NCELLS && cmp == 0; ++idx) {
			int img = sigmaA[SA[pg.g.mappedCell[idx]]];
			int own = A[g_canonPoint[idx]];
			if (img < own) cmp = -1;
			else if (img > own) cmp = +1;
		}
		for (int idx = 0; idx < NCELLS && cmp == 0; ++idx) {
			int img = sigmaB[SB[pg.g.mappedCell[idx]]];
			int own = B[g_canonPoint[idx]];
			if (img < own) cmp = -1;
			else if (img > own) cmp = +1;
		}

		if (cmp < 0) {
			if (pg.g.swapSquares) g_pair_swap_rejects.fetch_add(1, std::memory_order_relaxed);
			else g_pair_stab_rejects.fetch_add(1, std::memory_order_relaxed);
			return false;
		}
	}
	return true;
}

// ---------------------------------------------------------------------------
// dynamic_clauses_<ID>.bin: log of automorphism-justified blocks. All multi-byte fields are little-endian.
//
// HEADER
//   4 bytes  magic "DYNC"
//   1 byte   format version (1)
//   1 byte   order (10)
//   1 byte   idBits = bits per automorphism element id = max(1, ceil(log2(E)))
//   1 byte   reserved (0)
//   4 bytes  uint32 E, the number of elements of the verified Aut(T), identity included
//   4 bytes  int32 template id (-1 for a text template)
//   E x 11 bytes, element i (id = position in this list):
//       1 byte  flags: bit0 transpose, bit1 swap_squares, bit2 identity
//       5 bytes row_dest[0..9], 4-bit nibbles, low nibble first (source row -> destination row)
//       5 bytes col_dest[0..9], same packing
//
// RECORDS until EOF. One record = one block justified by one element. A record is a little-endian bit string (first field in the lowest bits), zero-padded to a whole byte:
//   1 bit        mode: 0 = cell list, 1 = cell bitmask
//   idBits       automorphism element id
//   mode 0:      7 bits N (number of cells), then N x 7 bits flat cell numbers p = r*10+c, ascending
//   mode 1:      100 bits, bit p set iff cell p is in the record (N = popcount)
//   N x 4 bits   symbol held by each cell, in ascending cell order
// The smaller mode is used (list up to 14 cells, bitmask from 15). Decoded, a record is the positive A literals var(0,r,c,s) = p*10 + s + 1 that the
// minimality comparison read, as they stood before the element was applied; their negation is a clause implied by the formula.
//
// A record is written for every rejection by the dynamic A-only scan (partial rejections in is_partial_solution(), full-grid rejections in operator()). 
// DynamicClauseDedup drops most repeats and a run killed mid-write can leave a truncated last record, which readers should discard.
// ---------------------------------------------------------------------------
static std::atomic<long long> g_dynamic_clause_lines{0};
static std::atomic<long long> g_dynamic_clause_bytes{0};
static std::atomic<long long> g_dynamic_clause_dups{0};
static int g_dynamic_id_bits = 1;

// ---------------------------------------------------------------------------
// Write-time de-duplication of records with bounded memory.
//
// Records are canonical, so equal records have equal bytes.
// The table starts at 64Ki slots and doubles up to DYNAMIC_DEDUP_MAX_MB (default 512, about 23 million records; 0 disables de-duplication).
// ---------------------------------------------------------------------------
#ifndef DYNAMIC_DEDUP_MAX_MB
#define DYNAMIC_DEDUP_MAX_MB 512
#endif

struct DynFingerprint {
	uint64_t lo = 0, hi = 0;
	bool empty() const { return lo == 0 && hi == 0; }
	bool operator==(const DynFingerprint& o) const { return lo == o.lo && hi == o.hi; }
};

struct DynamicClauseDedup {
	std::vector<DynFingerprint> slots;   // power-of-two size once allocated
	size_t used = 0;
	size_t maxSlots = 0;                 // power of two, 0 = de-duplication disabled
	bool full = false;                   // the cap stopped at least one fingerprint from being remembered

	DynamicClauseDedup() {
		const unsigned long long budget = (unsigned long long)DYNAMIC_DEDUP_MAX_MB << 20;
		if (budget >= 2 * sizeof(DynFingerprint)) {
			size_t n = 1;
			while ((unsigned long long)n * 2 * sizeof(DynFingerprint) <= budget) n *= 2;
			maxSlots = n;
		}
	}

	static size_t initialSlots(size_t cap) { return cap < ((size_t)1 << 16) ? cap : ((size_t)1 << 16); }

	// Inserts a fingerprint known to be absent into a table with room.
	static void insertAbsent(std::vector<DynFingerprint>& t, const DynFingerprint& fp) {
		const size_t mask = t.size() - 1;
		size_t i = (size_t)fp.lo & mask;
		while (!t[i].empty()) i = (i + 1) & mask;
		t[i] = fp;
	}

	// Returns true if fp was already recorded (the caller skips the record); otherwise remembers it if there is room and returns false.
	bool seenOrInsert(DynFingerprint fp) {
		if (maxSlots == 0) return false;
		if (fp.empty()) fp.lo = 1;   // all-zero is the empty marker
		if (slots.empty()) slots.assign(initialSlots(maxSlots), DynFingerprint{});

		size_t mask = slots.size() - 1;
		size_t i = (size_t)fp.lo & mask;
		while (!slots[i].empty()) {
			if (slots[i] == fp) return true;
			i = (i + 1) & mask;
		}

		if ((used + 1) * 10 > slots.size() * 7) {   // would exceed 70% load
			if (slots.size() * 2 > maxSlots) { full = true; return false; }
			std::vector<DynFingerprint> bigger(slots.size() * 2, DynFingerprint{});
			for (const DynFingerprint& v : slots) if (!v.empty()) insertAbsent(bigger, v);
			slots.swap(bigger);
			insertAbsent(slots, fp);
		} else {
			slots[i] = fp;
		}
		++used;
		return false;
	}

	size_t bytes() const { return slots.capacity() * sizeof(DynFingerprint); }
};

static inline DynFingerprint dynFingerprint(const std::string& rec) {
	const auto* p = reinterpret_cast<const unsigned char*>(rec.data());
	const uint64_t n = rec.size();

	uint64_t h1 = 0x517cc1b727220a95ULL ^ n;
	uint64_t h2 = 0x243f6a8885a308d3ULL + n;

	for (size_t i = 0; i < n; ++i) {
		const uint64_t x = p[i];
		h1 = es_mix64(h1 ^ (x + 0x9e3779b97f4a7c15ULL));
		h2 = es_mix64(h2 + x * 0xff51afd7ed558ccdULL + 0xc4ceb9fe1a85ec53ULL);
	}

	DynFingerprint f;
	f.lo = h1;
	f.hi = h2;
	return f;
}

static DynamicClauseDedup g_dynamicDedup;

// Appends the low n bits (n <= 57) of v to `out` at bit position `bitpos`, LSB first, growing `out` as needed.
static inline void dynPutBits(std::string& out, size_t& bitpos, uint64_t v, int n) {
	if (n <= 0) return;
	v &= (n >= 64) ? ~0ULL : ((1ULL << n) - 1);
	const size_t need = (bitpos + n + 7) / 8;
	if (out.size() < need) out.resize(need, '\0');
	size_t byte = bitpos >> 3;
	int off = (int)(bitpos & 7);
	int left = n;
	while (left > 0) {
		out[byte] = (char)((uint8_t)out[byte] | (uint8_t)((v << off) & 0xFF));
		int took = 8 - off; if (took > left) took = left;
		v >>= took; left -= took; ++byte; off = 0;
	}
	bitpos += n;
}

static_assert(NCELLS <= 100, "dynamic_clauses record format supports at most 100 cells");
static_assert(order <= 16, "dynamic_clauses record format stores symbols in 4 bits");

// Encodes one record into `out`. `reason` is a bitmask over flat cells; cells with val < 0 are dropped.
static void encodeDynamicClauseRecord(std::string& out, int idBits, int elemId, const int8_t* val, __uint128_t reason) {
	int cells[NCELLS]; int n = 0;
	__uint128_t mask = 0;
	for (int p = 0; p < NCELLS; ++p)
		if (((reason >> p) & 1) && val[p] >= 0) { cells[n++] = p; mask |= (__uint128_t)1 << p; }

	assert(elemId >= 0 && (idBits >= 31 || elemId < (1 << idBits)));   // otherwise the id would be truncated
	out.clear();
	size_t bp = 0;
	const bool useMask = n >= 15;   // list costs 7 + 7n bits, mask costs 100 bits
	dynPutBits(out, bp, useMask ? 1 : 0, 1);
	dynPutBits(out, bp, (uint64_t)elemId, idBits);
	if (useMask) {
		dynPutBits(out, bp, (uint64_t)(mask & (((__uint128_t)1 << 50) - 1)), 50);
		dynPutBits(out, bp, (uint64_t)(mask >> 50), 50);
	} else {
		dynPutBits(out, bp, (uint64_t)n, 7);
		for (int i = 0; i < n; ++i) dynPutBits(out, bp, (uint64_t)cells[i], 7);
	}
	for (int i = 0; i < n; ++i) dynPutBits(out, bp, (uint64_t)val[cells[i]], 4);
}

static void dynPutLE(std::string& o, uint64_t v, int bytes) {
	for (int i = 0; i < bytes; ++i) o.push_back((char)((v >> (8 * i)) & 0xFF));
}

static void writeDynamicClausesHeader() {
#if WRITE_DYNAMIC_CLAUSES == 1
	if (!dynamic_clauses_file.is_open()) return;
	const size_t E = g_template_auts.size();
	g_dynamic_id_bits = 1;
	while ((1ULL << g_dynamic_id_bits) < E) ++g_dynamic_id_bits;

	std::string h;
	h += "DYNC";
	h.push_back((char)1);                        // version
	h.push_back((char)order);
	h.push_back((char)g_dynamic_id_bits);
	h.push_back((char)0);                        // reserved
	dynPutLE(h, (uint64_t)E, 4);
	dynPutLE(h, (uint64_t)(uint32_t)(int32_t)TEMPLATE_ID, 4);
	for (const TemplateAuto& a : g_template_auts) {
		uint8_t flags = (uint8_t)((a.transpose ? 1 : 0) | (a.swap_squares ? 2 : 0) | (templateAutoIsIdentity(a) ? 4 : 0));
		h.push_back((char)flags);
		for (int which = 0; which < 2; ++which) {
			const array<int, 10>& d = which ? a.col_dest : a.row_dest;
			for (int k = 0; k < 5; ++k)
				h.push_back((char)((d[2 * k] & 0xF) | ((d[2 * k + 1] & 0xF) << 4)));
		}
	}
	dynamic_clauses_file.write(h.data(), (std::streamsize)h.size());
	dynamic_clauses_file.flush();
	g_dynamic_clause_bytes.fetch_add((long long)h.size(), std::memory_order_relaxed);
#endif
}

// ---------------------------------------------------------------------------
// DynamicAOnlyPolicy: propagator policy, it observes only A while B is completed existentially by the formula and enumerated separately by the refinement step. 
// With only_neg, blocking a complete assignment negates its positive observed literals, which removes only A.
//
//   notify_assignment  Called for every assignment and backtrack of an A variable. Maintains val[] (per-symbol cell sets) 
//                      and for each completed symbol transversal its candidate-line index (cand_hash_A).
//   is_partial_solution Rejects a partial A if (i) bFeasible() fails: the completed transversals leave fewer than `order` B lines; or (ii) findRenormalizedWitness() finds
//                      a generator whose renormalized image is lexicographically smaller on the assigned prefix.
//   minimize           Cuts the blocking clause down to the cells that justified the rejection, so it prunes a whole family of A's.
//   operator()         At a complete A: repeats the minimality check on the full grid, passes A to solve_partial_solution(), and returns false so A is blocked either way.
//
// ---------------------------------------------------------------------------
struct DynamicAOnlyPolicy {
	// Symbol of A at each flat cell, -1 if unassigned.
	mutable array<int8_t, NCELLS> val{};

	// Bit i set iff val[g_canonPoint[i]] >= 0, i.e. assigned cells in canonical order. Always mirrors val[], assigned prefix is the number of trailing one bits.
	mutable __uint128_t canon_assigned_ = 0; //(Bits 100..127 stay zero)

	// Cells holding each symbol; a symbol whose ten cells are all assigned is a completed transversal, looked up in cand_hash_A.
	mutable __uint128_t sym_points[order] = {};
	mutable int sym_cnt[order] = {};
	mutable int sym_A_idx[order];      // candidate-line index of a completed transversal, -1 if none or incomplete
	mutable int complete_count = 0;    // completed transversals
	mutable int candidate_count = 0;   // completed transversals that are candidate lines

	// Why the last rejection happened, so minimize() can shorten the clause.
	enum class RejectKind { NONE, SYMMETRY, B_INFEASIBLE };
	mutable RejectKind last_reject_kind_ = RejectKind::NONE;
	mutable __uint128_t last_reason_points_ = 0;

	// Bumped whenever the set of completed transversals changes; caches the B-feasibility result across calls that leave it unchanged.
	mutable uint64_t transversal_version_ = 0;
	mutable uint64_t bfeas_version_ = ~0ULL;
	mutable bool bfeas_result_ = true;
	mutable __uint128_t bfeas_reason_ = 0;

	DynamicAOnlyPolicy() {
		val.fill((int8_t)-1);
		for (int s = 0; s < order; ++s) sym_A_idx[s] = -1;
	}

	// lit > 0: the variable became true; lit == 0: the assignment was retracted; lit < 0 (false) is ignored. A is exactly variables 1..order^3, so range checks that if variable belongs to A.
	void notify_assignment(int variable, int lit) const {
		if (!isAVar(variable)) return;
		if (lit < 0) return;

		bump(g_a_notify_calls);

		const int point = g_varPoint[variable];
		const int s     = g_varSym[variable];
		val[point] = lit > 0 ? (int8_t)s : (int8_t)-1;
		{
			const __uint128_t cbit = (__uint128_t)1 << g_pointCanon[point];
			if (lit > 0) canon_assigned_ |= cbit;
			else         canon_assigned_ &= ~cbit;
		}

		const __uint128_t bit = (__uint128_t)1 << point;
		const bool was_complete = (sym_cnt[s] == order);

		if (lit > 0) {
			if (!(sym_points[s] & bit)) {
				sym_points[s] |= bit;
				++sym_cnt[s];
			}
		} else {
			if (sym_points[s] & bit) {
				sym_points[s] &= ~bit;
				--sym_cnt[s];
			}
		}

		const bool now_complete = (sym_cnt[s] == order);
		if (now_complete && !was_complete) {
			++complete_count;
			++transversal_version_;
			auto it = cand_hash_A.find(sym_points[s]);
			if (it != cand_hash_A.end()) {
				sym_A_idx[s] = it->second;
				++candidate_count;
			} else {
				sym_A_idx[s] = -1;
			}
		} else if (!now_complete && was_complete) {
			--complete_count;
			++transversal_version_;
			if (sym_A_idx[s] >= 0) --candidate_count;
			sym_A_idx[s] = -1;
		}
	}

	// Length of the assigned prefix of A in canonical order: the count of trailing ones of canon_assigned_ (NCELLS if all assigned).
	// Kept as a bitmask rather than a running prefix length, since a retraction would force a rescan for the latter.
	size_t currentPrefix() const {
		const __uint128_t un = ~canon_assigned_;
		const uint64_t lo = (uint64_t)un;
		if (lo) return (size_t)__builtin_ctzll(lo);
		return 64 + (size_t)__builtin_ctzll((uint64_t)(un >> 64));
	}

	// Builds sigma_g from the current A. Returns false while the source line of A is not fully assigned, in which case the generator cannot be applied yet.
	bool buildRenormalization(const AOnlyGen& ag, array<int8_t, 10>& sym) const {
		sym.fill((int8_t)-1);
		for (int c = 0; c < order; ++c) {
			int v = val[ag.srcRow0[c]];
			if (v < 0) return false;
			// The ten values come from a line of a Latin square, hence are distinct; bail out rather than reject if that ever fails.
			if (sym[v] >= 0) return false;
			sym[v] = g_row0LabelA[c];
		}
		return true;
	}

	// Compares A with the renormalized image sigma_g(A o g) over the first `prefix` canonical cells.
	// Returns -1 if the image is smaller, +1 if larger, 0 if equal or an image cell is still unassigned. stopIdx is the canonical index where the scan stopped. 
	int compareRenormalized(const AOnlyGen& ag, size_t prefix, const array<int8_t, 10>& sym, int& stopIdx) const {
		const uint8_t* mapped = ag.g.mappedCell.data();
		const uint8_t* canon  = g_canonPoint.data();
		const int8_t*  v      = val.data();
		const int n = (int)prefix;
		for (int idx = 0; idx < n; ++idx) {
			const int aSrc = v[mapped[idx]];
			if (aSrc < 0) { stopIdx = idx; return 0; }
			const int aImg  = sym[aSrc];
			const int aOrig = v[canon[idx]];
			if (aImg != aOrig) { stopIdx = idx; return aImg < aOrig ? -1 : +1; }
		}
		stopIdx = n;
		return 0;
	}

	// Returns the index of the first generator proving the prefix non-minimal, or -1. Sets last_reason_points_ for a rejection.
	int findRenormalizedWitness(size_t prefix) const {
		array<int8_t, 10> sym{};

		for (size_t gi = 0; gi < g_aOnlyGens.size(); ++gi) {
			const AOnlyGen& ag = g_aOnlyGens[gi];

			if (!buildRenormalization(ag, sym)) continue;

			int stopIdx = 0;
			if (compareRenormalized(ag, prefix, sym, stopIdx) >= 0) continue;

			// The rejection depends on the compared cells, the source cells they were read from, and the line that defined sigma_g.
			__uint128_t reason = 0;
			for (int idx = 0; idx <= stopIdx && idx < NCELLS; ++idx) {
				reason |= (__uint128_t)1 << g_canonPoint[idx];
				reason |= (__uint128_t)1 << ag.g.mappedCell[idx];
			}
			for (int c = 0; c < order; ++c)
				reason |= (__uint128_t)1 << ag.srcRow0[c];
			last_reason_points_ = reason;
			return (int)gi;
		}
		return -1;
	}

	// B-feasibility of the completed transversals. Fewer than `order` survivors means no exact cover exists however the rest of A is filled in. 
	// A completed transversal that is not a candidate line can never occur in a refinement. On failure, last_reason_points_ is the union of the completed transversals.
	bool bFeasible() const {
		if (!intersects_once_BA || complete_count == 0) return true;
		if (transversal_version_ == bfeas_version_) {
			last_reason_points_ = bfeas_reason_;
			return bfeas_result_;
		}

		static thread_local vector<uint64_t> acc;
		const int words = rows_B;
		acc.assign((size_t)words, ~0ULL);
		acc[words - 1] = last_word_mask;

		__uint128_t reason = 0;
		bool ok = true;
		for (int s = 0; s < order && ok; ++s) {
			if (sym_cnt[s] != order) continue;
			reason |= sym_points[s];

			const int line = sym_A_idx[s];
			if (line < 0) {
				ok = false;
				break;
			}

			const uint64_t* row = intersects_once_BA + (long long)line * words;
			int pc = 0;
			for (int w = 0; w < words; ++w) {
				acc[w] &= row[w];
				pc += __builtin_popcountll(acc[w]);
			}
			if (pc < order) ok = false;
		}

		bfeas_version_ = transversal_version_;
		bfeas_result_ = ok;
		bfeas_reason_ = ok ? (__uint128_t)0 : reason;
		last_reason_points_ = bfeas_reason_;
		return ok;
	}

	// Appends record to dynamic_clauses_<ID>.bin for block justified by generator `gi`. Call straight after findRenormalizedWitness() returned gi, while val[] and last_reason_points_ 
	// still describe the rejection. Every false result from is_partial_solution()/operator() is followed by a clause added to the solver, so each record corresponds to one added clause.
	void logAutomorphismBlock(int gi) const {
#if WRITE_DYNAMIC_CLAUSES == 1
		if (gi < 0 || g_test_mode || !dynamic_clauses_file.is_open()) return;
		static thread_local std::string rec;
		encodeDynamicClauseRecord(rec, g_dynamic_id_bits, g_aOnlyGens[gi].autIdx, val.data(), last_reason_points_);
		if (g_dynamicDedup.seenOrInsert(dynFingerprint(rec))) {
			g_dynamic_clause_dups.fetch_add(1, std::memory_order_relaxed);
			return;
		}
		dynamic_clauses_file.write(rec.data(), (std::streamsize)rec.size());
		g_dynamic_clause_lines.fetch_add(1, std::memory_order_relaxed);
		g_dynamic_clause_bytes.fetch_add((long long)rec.size(), std::memory_order_relaxed);
#else
		(void)gi;
#endif
	}

	// Returns false (the branch is provably prunable) with last_reject_kind_/last_reason_points_ describing why.
	bool is_partial_solution(const std::vector<int>& /*pos_vars*/) const {
		DYN_TIME_SCOPE(g_a_is_partial_ns);
		bump(g_a_partial_calls);
		last_reject_kind_ = RejectKind::NONE;

		size_t prefix = currentPrefix();
		bump(g_a_prefix_sum, (long long)prefix);

		// B-feasibility first: it is cached, independent of the prefix (completed transversals need not form one), and rejects the most branches.
		{
#if TRACK_TIME == 1
			// Two clock reads per call are measurable here, so bfeas_time is only collected in TRACK_TIME builds (it reads 0 otherwise).
			auto t0 = chrono::steady_clock::now();
#endif
			bool feasible = bFeasible();
#if TRACK_TIME == 1
			bump(g_a_bfeas_ns, chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now() - t0).count());
#endif
			if (!feasible) {
				last_reject_kind_ = RejectKind::B_INFEASIBLE;
				bump(g_a_partial_rejects);
				bump(g_a_bfeas_rejects);
				return false;
			}
		}

		if (prefix == 0) return true;

		const int witness = findRenormalizedWitness(prefix);
		if (witness >= 0) {
			last_reject_kind_ = RejectKind::SYMMETRY;
			logAutomorphismBlock(witness);
			bump(g_a_partial_rejects);
			bump(g_a_symmetry_rejects);
			return false;
		}
		return true;
	}

	bool should_early() const { return true; }

	// Keep only the literals of the reason cells; the shorter clause is implied by the same fact and prunes more.
	void minimize(std::vector<int>& clause) const {
		DYN_TIME_SCOPE(g_a_minimize_ns);
		if (last_reject_kind_ == RejectKind::NONE) return;
		const __uint128_t reason = last_reason_points_;
		if (reason == 0) return;

		static thread_local std::vector<int> keep;   // reused so the rewrite does not allocate
		keep.clear();
		keep.reserve(clause.size());
		for (int lit : clause) {
			const int v = lit < 0 ? -lit : lit;
			if (!isAVar(v)) { keep.push_back(lit); continue; }   // not an A variable
			if (((reason >> g_varPoint[v]) & 1) != 0) keep.push_back(lit);
		}
		if (!keep.empty() && keep.size() < clause.size()) {
			g_a_clause_lits_before.fetch_add((long long)clause.size(), std::memory_order_relaxed);
			g_a_clause_lits_after.fetch_add((long long)keep.size(), std::memory_order_relaxed);
			g_a_clauses_minimized.fetch_add(1, std::memory_order_relaxed);
			clause.swap(keep);
		}
	}

	bool operator()(const std::vector<int>& solution) const {
		DYN_TIME_SCOPE(g_a_operator_ns);
		(void)solution;

		// Reached only once every observed A variable is assigned.
		if (complete_count != order) return true;

		g_a_full_models.fetch_add(1, std::memory_order_relaxed);

		// Authoritative minimality check on the full grid, in case is_partial_solution() missed it.
		const int fullWitness = findRenormalizedWitness(NCELLS);
		if (fullWitness >= 0) {
			logAutomorphismBlock(fullWitness);
			// No B can rescue a non-minimal A, so skip the refinement and just block it.
			g_a_full_rejects.fetch_add(1, std::memory_order_relaxed);
			return false;
		}

		++g_raw_solutions_seen;
		g_a_sent_to_refinement.fetch_add(1, std::memory_order_relaxed);

		// A refinement needs all ten A transversals to be candidate lines and at least `order` surviving B lines (cached by is_partial_solution()).
		if (candidate_count == order && bFeasible())
			(void)solve_partial_solution(sym_A_idx);

		if (g_raw_solutions_seen % 50000 == 0)
			cout << "[A " << g_raw_solutions_seen << "] "
				 << "refinements=" << total_refinements
				 << " (partial_count=" << partial_count << ")"
				 << " partial_calls=" << g_a_partial_calls.load(std::memory_order_relaxed)
				 << " partial_rejects=" << g_a_partial_rejects.load(std::memory_order_relaxed)
				 << " full_rejects=" << g_a_full_rejects.load(std::memory_order_relaxed)
				 << " sent_to_refinement=" << g_a_sent_to_refinement.load(std::memory_order_relaxed)
				 << "\n";

		return false;
	}

	explicit operator bool() const { return true; }

	static constexpr bool notifyAssignment = true;
	static constexpr bool earlyClause = true;
	static constexpr bool minimizeClause = true;
};

// -----------------------------------------------------------------------------
// Cube-and-conquer (optional; enabled by --r)
//
// march_cu splits the CNF into disjoint cubes (partial assignments of A's variables) and each cube is solved on its own copy of the base solver. 
// march_cu is restricted with -m Q_MAX_VAR to branch only on variables 1..Q_MAX_VAR, which by var()'s layout are exactly A's, so the cubes partition the assignments of A 
// and no two cubes can find the same A. Solving every cube and summing gives the same result as one solve.
//
// Cubing parameters are fixed: the root cubing always uses r = CUBE_ROOT_R (100) and every split uses r = CUBE_SPLIT_R (40). There is no tuning.

// A occupies variables 1..Q_MAX_VAR; passed to march_cu's -m so it only branches on A.
// march_cu's -m value is g_cubeMaxVar (see setupVariableLayout()): the total size of the blocks selected with --cube-vars, which are placed first.

static string g_march_cu_path = default_march_cu_path;   // --march-cu

// Fixed march_cu -r values (no tuning). A different value can still be given with --r (root) or --split <cube>:<r>.
static const int CUBE_ROOT_R  = 100;   // first pass over a template
static const int CUBE_SPLIT_R = 40;    // every split of a timed-out cube
// r of the cubing this run generates or reuses (the root's, or the last --split level's). Only |r| is used (a negative value from older job scripts still works).
static int CUBE_R_PARAM = CUBE_ROOT_R;
static int CUBE_LIMIT   = 0;   // march_cu -l: cap on the number of cubes; 0 keeps march_cu's default
static int CUBE_START   = 0;   // first cube to solve (inclusive), to split a run across invocations
static int CUBE_END     = 0;   // last cube to solve (exclusive); <= 0 means through the last cube
static string JOB_ID    = "";  // keeps output filenames apart for concurrent runs
static string g_templateTag = "adhoc";   // template record number (templates.bin) or file stem (text template); used in cube file names

// ---- Split mode (cube-on-cube) ----
// A split run re-cubes ONE cube of an earlier cubing: the formula is the base encoding plus that cube's literals as unit clauses (the "prefix"),
// march_cu cubes that sub-instance, and every resulting sub-cube is solved on the base solver plus prefix plus sub-cube literals.
// The sub-cubes partition the parent cube, so the parent run must skip that cube (--skip-cube) and the totals of the two runs add up with no overlap.
// --split <cube>:<r> may be repeated to split a cube of a previous split (outermost first). The r of the LAST --split (default 40) is the one used to cube the split;
// the earlier levels, and --r for the root cubing, only identify the files the prefix is read from (they are never regenerated).
struct SplitLevel { int cube; int r; };
static vector<SplitLevel> g_splitChain;   // empty = ordinary run
static bool g_isSplitRun = false;         // true iff g_splitChain is non-empty (set once, after the arguments are parsed)
static int  g_rootR = 0;                  // split runs: the --r of the root cubing the chain starts from
static vector<int> g_cubePrefix;          // split runs: literals of the cubes being split, added as units to every solver that is copied from the base solver
static string g_rootDir;                  // <scratch>/template_NNNN: the directory of the stage-1 run; split runs live below it (see nodeDir())
// ===== MAX SPLIT DEPTH is assigned here (default 2). Raise this number, or pass --max-split-depth <n>, to allow splits of splits to nest deeper. =====
// A run at this depth cannot be split again, so its cubes have no timeout.
static int g_maxSplitDepth = 2;        // --max-split-depth: runs nested deeper than this cannot be split, so the cube timeout is switched off at that depth
static long long g_deadlineEpoch = 0;     // --deadline <unix seconds>: a cube is only started if it can still use its full timeout before this time (0 = none)
static bool   g_deadlineReached = false;  // the cube loop stopped because of the deadline
static string g_expectCubesHash;          // --expect-cubes-hash: refuse to run on a cubes file that is not the one a previous job logged
static string g_expectCubeHash;           // --expect-cube-hash: split runs: hash of the cube being split, as logged by the "[split-mark]" line of the parent run
static unordered_set<int> CUBE_SKIP;      // cubes of the final cube list that are not solved (--skip-cube)

// A real cube whose solve takes longer than this is abandoned and marked as "to be split": it is skipped (its partial output is discarded, see solveOneCube()),
// and the final report lists it so it can be re-cubed with --split in a later run. 0 disables the limit.
static double CUBE_SOLVE_TIMEOUT_SECONDS = 3600.0;   // --cube-timeout <seconds>
struct SplitMarkedCube { int index; int literals; double seconds; };
// The limit that applies to THIS run: a run at --max-split-depth cannot be split any further, so there its cubes must be solved however long they take.
static double effectiveCubeTimeout() {
	return ((int)g_splitChain.size() >= g_maxSplitDepth) ? 0.0 : CUBE_SOLVE_TIMEOUT_SECONDS;
}
static vector<SplitMarkedCube> g_splitMarkedCubes;   // cubes of THIS run (numbered as in this run's cubes file) that hit the limit

static double total_cube_creation_time = 0.0;   // solver copy + cube literals, real cubes only
static double total_cube_solve_time    = 0.0;   // CaDiCaL solve time, real cubes only
static double total_cube_gen_time      = 0.0;   // last march_cu invocation
static double cumulative_cube_gen_time = 0.0;   // CNF dump + march_cu, summed over every invocation (all tuning rounds)
static int    cube_count = 0;                   // cubes returned by the last generateCubes()

// Parses a march_cu .icnf file: each cube is a line "a <literals> 0".
static vector<vector<int>> parseCubesFile(const string& path) {
	vector<vector<int>> cubes;
	ifstream f(path);
	if (!f.is_open()) {
		cerr << "[cubing] Cannot open cubes file: " << path << "\n";
		return cubes;
	}
	string line;
	while (getline(f, line)) {
		if (line.empty() || line[0] != 'a') continue;
		istringstream ss(line.substr(2));
		vector<int> cube;
		int lit;
		while (ss >> lit && lit != 0)
			cube.push_back(lit);
		cubes.push_back(std::move(cube));
	}
	return cubes;
}

static inline int absInt(int x) { return x < 0 ? -x : x; }

// r used by split level j (0-based). The last level is the one being generated, so it follows CUBE_R_PARAM;
// the earlier levels are fixed. All are taken as absolute values because tuning settles r negated.
static int splitLevelR(size_t j) {
	return absInt(j + 1 == g_splitChain.size() ? CUBE_R_PARAM : g_splitChain[j].r);
}

// File name (no directory, no suffix) of the cubes obtained after `depth` splits: t{TEMPLATE}-r{R}-m{M} for the root cubing (depth 0), then -s{cube}-r{R} per split.
static string cubesStem(size_t depth) {
	ostringstream n;
	n << "t" << g_templateTag << "-r" << absInt(g_isSplitRun ? g_rootR : CUBE_R_PARAM) << "-m" << g_cubeMaxVar;
	for (size_t j = 0; j < depth && j < g_splitChain.size(); ++j)
		n << "-s" << g_splitChain[j].cube << "-r" << splitLevelR(j);
	return n.str();
}

// FNV-1a, 64 bit: identifies a cubes file / a cube across jobs (not a security hash; it guards against using the wrong file after a regeneration).
static string fnv64Hex(const void* data, size_t n, uint64_t h = 1469598103934665603ULL) {
	const unsigned char* p = (const unsigned char*)data;
	for (size_t i = 0; i < n; ++i) { h ^= p[i]; h *= 1099511628211ULL; }
	char buf[20];
	snprintf(buf, sizeof buf, "%016llx", (unsigned long long)h);
	return buf;
}
static string hashCube(const vector<int>& cube) {
	return fnv64Hex(cube.data(), cube.size() * sizeof(int));
}
static string hashFile(const string& path) {
	ifstream f(path, ios::binary);
	uint64_t h = 1469598103934665603ULL;
	char buf[1 << 16];
	while (f.read(buf, sizeof buf) || f.gcount() > 0) {
		const size_t n = (size_t)f.gcount();
		for (size_t i = 0; i < n; ++i) { h ^= (unsigned char)buf[i]; h *= 1099511628211ULL; }
	}
	char out[20];
	snprintf(out, sizeof out, "%016llx", (unsigned long long)h);
	return out;
}

// Directory of the node `depth` levels below the root run: the root itself for 0, then <root>/splits/s<cube>/splits/s<cube>/... along the --split chain.
// Every node keeps its own cubes file, logs, solutions, reports and proofs in its own directory, so a split run never touches the files of the run it splits
// and any number of split runs can go on at the same time with the stage-1 run.
static string nodeDir(size_t depth) {
	string d = g_rootDir;
	for (size_t k = 0; k < depth && k < g_splitChain.size(); ++k)
		d += "/splits/s" + to_string(g_splitChain[k].cube);
	return d;
}

// Two things that also change the cubes are appended only when they differ from the default, so default names stay exactly t-r-m:
// -l{limit} when --cube-limit is used, and -v{blocks} when cubing on something other than A alone (A and B both give m=1000 but number the variables differently).
// Every level of a chain was made with the same options, so the suffix is the same for all of them.
static string cubesFilePathAt(size_t depth) {
	ostringstream n;
	n << nodeDir(depth) << "/" << cubesStem(depth);
	if (CUBE_LIMIT > 0) n << "-l" << CUBE_LIMIT;
	if (g_cubeVarsTag != "A") n << "-v" << g_cubeVarsTag;
	n << ".cubes";
	return n.str();
}

// The cubes file of the current run (the last level of the chain, or the root cubing), in the run's own directory.
static string cubesFilePath() {
	return cubesFilePathAt(g_splitChain.size());
}

// Split runs: reads the cubes being split from their files and fills g_cubePrefix with their literals, outermost first. Does not generate anything: every parent file must already exist.
// Level j's cube lives in the cubes file of node j. Returns false (after saying why) if a file is missing, an index is out of range, the literals contradict each
// other, or the last cube is not the one the parent run logged (--expect-cube-hash).
static bool loadSplitPrefix() {
	g_cubePrefix.clear();
	unordered_set<int> seen;
	for (size_t j = 0; j < g_splitChain.size(); ++j) {
		const string path = cubesFilePathAt(j);
		if (!std::filesystem::exists(path)) {
			cerr << "[split] Parent cubes file for level " << j << " not found: " << path
				 << "\n        (--r for the root and the cube:r of each earlier --split must match the run that produced it)\n";
			return false;
		}
		const vector<vector<int>> parent = parseCubesFile(path);
		const int idx = g_splitChain[j].cube;
		if (idx < 0 || idx >= (int)parent.size()) {
			cerr << "[split] Cube " << idx << " does not exist in " << path << " (" << parent.size() << " cubes)\n";
			return false;
		}
		const string h = hashCube(parent[idx]);
		for (int lit : parent[idx]) {
			if (seen.count(-lit)) {
				cerr << "[split] Cube " << idx << " of " << path << " contradicts the cubes it is nested in (literal " << lit << ")\n";
				return false;
			}
			if (seen.insert(lit).second) g_cubePrefix.push_back(lit);
		}
		cerr << "[split] level=" << j << " cube=" << idx << " lits=" << parent[idx].size() << " cube_hash=" << h << " file=" << path << "\n";
		if (j + 1 == g_splitChain.size() && !g_expectCubeHash.empty() && g_expectCubeHash != h) {
			cerr << "[split] FATAL: cube " << idx << " of " << path << " has hash " << h << " but the parent run logged " << g_expectCubeHash
				 << ": the cubes file is not the one the cube was marked in. Refusing to split a different cube.\n";
			return false;
		}
	}
	cerr << "[split] Prefix of " << g_cubePrefix.size() << " unit literals is added to the base formula, to every probe solve and to every real solve.\n";
	return true;
}

// Adds the split prefix (empty for an ordinary run) and then the cube's own literals as unit clauses.
static void addCubeUnits(CaDiCaL::Solver& s, const vector<int>& cube) {
	for (int lit : g_cubePrefix) s.clause(lit);
	for (int lit : cube) s.clause(lit);
}

// Produces the cubes for the current parameters, from the file on disk if it is already there and populated, otherwise by running march_cu.
// Every generated file is kept, so a later run never regenerates it: the cubes file is created once, when the run (or split) first starts, and then only reused.
// One machine-readable line per cubes file in use: the job scripts keep the hash so that a later job can insist on the same partition (--expect-cubes-hash).
// A run that reuses an existing file stops here if the file is not the one that was expected: cube numbers from an earlier job would mean other cubes.
static void announceCubes(const string& path, size_t count, bool reused) {
	const string h = hashFile(path);
	cerr << "[cubes] file=" << path << " count=" << count << " hash=" << h << " r=" << absInt(CUBE_R_PARAM) << "\n";
	if (reused && !g_expectCubesHash.empty() && g_expectCubesHash != h) {
		cerr << "[cubes] FATAL: expected hash " << g_expectCubesHash << " but the file has " << h << ". Cube numbers of the earlier jobs would refer to different cubes; stopping.\n";
		cerr.flush();
		std::_Exit(3);
	}
}

static vector<vector<int>> generateCubes(CaDiCaL::Solver& base_solver, const string& parent_dir) {
	auto t0 = chrono::steady_clock::now();

	// The CNF depends on the template and the projection (--cube-vars), not on r, so it is shared by all rounds. A split run's CNF also contains the prefix,
	// so it is named after the chain (up to the cube being split, without the r of the last level) to keep it apart from the plain encoding and from other splits.
	string cnf_path   = parent_dir + "/encoding_" + g_templateTag + "_" + g_cubeVarsTag + ".cnf";
	if (g_isSplitRun)
		cnf_path = parent_dir + "/encoding_" + cubesStem(g_splitChain.size() - 1) + "-s" + to_string(g_splitChain.back().cube) + "_" + g_cubeVarsTag + ".cnf";
	string cubes_path = cubesFilePath();

	{
		vector<vector<int>> existing;
		if (std::filesystem::exists(cubes_path)) existing = parseCubesFile(cubes_path);   // a missing file is the normal first-run case, not an error
		if (!existing.empty()) {
			cerr << "[cubing] Reusing existing cubes file (skipping march_cu): " << cubes_path << " (" << existing.size() << " cubes)\n";
			cube_count = (int)existing.size();
			announceCubes(cubes_path, existing.size(), true);
			// total_cube_gen_time / cumulative_cube_gen_time are left alone: no march_cu time was spent in this run.
			return existing;
		}
	}
		{
		{
			cerr << "[cubing] Writing CNF to: " << cnf_path << "\n";
			CaDiCaL::Solver dumper;
			base_solver.copy(dumper);
			for (int lit : g_cubePrefix)   // split run: the formula march_cu cubes is base + parent cube(s)
				dumper.clause(lit);
			// Written under a private name and renamed, so a concurrent job never reads (or overwrites) a half-written CNF.
			const string cnf_tmp = cnf_path + ".tmp." + to_string((long long)getpid());
			fflush(stdout);
			int stdout_save = dup(fileno(stdout));
			if (!freopen(cnf_tmp.c_str(), "w", stdout)) {
				dup2(stdout_save, fileno(stdout));
				close(stdout_save);
				cerr << "[cubing] Cannot write " << cnf_tmp << "\n";
				return {};
			}
			dumper.dump_cnf();
			fflush(stdout);
			dup2(stdout_save, fileno(stdout));
			close(stdout_save);
			clearerr(stdout);
			std::error_code cnf_ec;
			std::filesystem::rename(cnf_tmp, cnf_path, cnf_ec);
			if (cnf_ec) {
				cerr << "[cubing] Cannot rename " << cnf_tmp << " to " << cnf_path << ": " << cnf_ec.message() << "\n";
				return {};
			}
		}

		ostringstream cmd;
		cmd << g_march_cu_path << " " << cnf_path << " -r " << absInt(CUBE_R_PARAM) << " -m " << g_cubeMaxVar;
		if (CUBE_LIMIT > 0)
			cmd << " -l " << CUBE_LIMIT;
		// march_cu writes to a temporary name and the file is renamed only on success, so a killed or failed run never leaves a half-written file under the final name
		// (which the reuse check above would otherwise pick up as populated).
		// The name carries the pid: several jobs of one template can reach this point at the same time (a fresh start, retried sections) and must not write the same temporary file.
		const string tmp_path = cubes_path + ".tmp." + to_string((long long)getpid());
		cmd << " -o " << tmp_path;

		cerr << "[cubing] Running: " << cmd.str() << "\n";
		int ret = system(cmd.str().c_str());
		double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
		if (ret != 0) {
			cerr << "[cubing] march_cu failed with exit code " << ret << "\n";
			std::remove(tmp_path.c_str());
			return {};
		}
		{
			std::error_code ec;
			std::filesystem::rename(tmp_path, cubes_path, ec);
			if (ec) {
				cerr << "[cubing] Cannot rename " << tmp_path << " to " << cubes_path << ": " << ec.message() << "\n";
				return {};
			}
		}
		cerr << "[cubing] Saved cubes to: " << cubes_path << "\n";
		cerr << "[cubing] Cubing time: " << elapsed << "s\n";
		total_cube_gen_time = elapsed;
		cumulative_cube_gen_time += elapsed;
	}

	auto cubes = parseCubesFile(cubes_path);
	cerr << "[cubing] Cubes generated: " << cubes.size() << "\n";
	if (!cubes.empty()) announceCubes(cubes_path, cubes.size(), false);
	if (cubes.empty() && g_isSplitRun)
		cerr << "[split] march_cu returned no cubes for the split cube: it either refuted the cube by propagation/lookahead (nothing to solve, but check its exit code above) or failed.\n";
	cube_count = (int)cubes.size();
	return cubes;
}

// Lets CaDiCaL unwind solve() once a cube has exceeded its time limit.
struct CubeTimeoutTerminator : public CaDiCaL::Terminator {
	chrono::steady_clock::time_point start;
	double limit_seconds;
	bool   hit = false;

	explicit CubeTimeoutTerminator(double limit_seconds_) : start(chrono::steady_clock::now()), limit_seconds(limit_seconds_) {}

	bool terminate() override {
		if (g_stop_requested) return true; // not a timeout, so `hit` stays false
		double elapsed = chrono::duration<double>(chrono::steady_clock::now() - start).count();
		if (elapsed > limit_seconds) {
			hit = true;
			return true;
		}
		return false;
	}
};

#if WRITE_CUBE_REPORTS == 1
// Snapshot of the global counters, so a cube's report shows only what that cube contributed (the counters are cumulative over the run).
struct CubeCounters {
	long long partial_calls, partial_rejects, sym_rejects, bfeas_rejects, full_models, full_rejects, sent, notify;
	long long pair_swap_rejects, pair_stab_rejects, pairs_examined;
	long long refinements, partials_processed, no_refinement;

	static CubeCounters now() {
		CubeCounters c;
		c.partial_calls     = g_a_partial_calls.load(std::memory_order_relaxed);
		c.partial_rejects   = g_a_partial_rejects.load(std::memory_order_relaxed);
		c.sym_rejects       = g_a_symmetry_rejects.load(std::memory_order_relaxed);
		c.bfeas_rejects     = g_a_bfeas_rejects.load(std::memory_order_relaxed);
		c.full_models       = g_a_full_models.load(std::memory_order_relaxed);
		c.full_rejects      = g_a_full_rejects.load(std::memory_order_relaxed);
		c.sent              = g_a_sent_to_refinement.load(std::memory_order_relaxed);
		c.notify            = g_a_notify_calls.load(std::memory_order_relaxed);
		c.pair_swap_rejects = g_pair_swap_rejects.load(std::memory_order_relaxed);
		c.pair_stab_rejects = g_pair_stab_rejects.load(std::memory_order_relaxed);
		c.pairs_examined    = (long long)g_pair_filter_examined;
		c.refinements       = (long long)total_refinements;
		c.partials_processed = (long long)partial_count;
		c.no_refinement     = (long long)skipped_partial_solutions;
		return c;
	}
};

// Writes <output_path>/cube-<cube_index>_report.log
static void writeCubeReport(int cube_index, const vector<int>& cube, int solve_result, long long count,
							double create_elapsed, double solve_elapsed, CaDiCaL::Solver& solver,
							const CubeCounters& before, const CubeCounters& after, bool split_marked = false) {
	const string path = output_path + "/cube-" + to_string(cube_index) + "_report.log";   // output_path is this run's own node directory
	{
	ofstream f(path);
	if (!f) {
		cerr << "[cubing] WARNING: cannot write cube report " << path << "\n";
		return;
	}
	if (g_isSplitRun) {
		f << "split_run: 1\n";
		f << "split_prefix_literals: " << g_cubePrefix.size() << "\n";
	}

	const char* res = solve_result == 10 ? "SAT (10)" : solve_result == 20 ? "UNSAT (20), search space exhausted" : "UNKNOWN (0), interrupted";
	f << "cube_index: " << cube_index << "\n";
	f << "template_id: " << TEMPLATE_ID << "\n";
	f << "cube_literals: " << cube.size() << "\n";
	f << "solve_result: " << res << "\n";
	if (split_marked)
		f << "SPLIT_MARKED: 1 (solve exceeded " << effectiveCubeTimeout() << "s; the cube was skipped, its results discarded and it must be re-cubed with --split)\n";
	f << "solve_time_s: " << solve_elapsed << "\n";
	f << "create_time_s: " << create_elapsed << "\n";
	f << "\n-- A-only policy (this cube) --\n";
	f << "is_partial_solution calls: " << after.partial_calls - before.partial_calls << "\n";
	f << "partial rejects: " << after.partial_rejects - before.partial_rejects
	  << " (symmetry " << after.sym_rejects - before.sym_rejects
	  << ", B-infeasible " << after.bfeas_rejects - before.bfeas_rejects << ")\n";
	f << "complete A models: " << after.full_models - before.full_models << "\n";
	f << "complete A rejected at full-grid check: " << after.full_rejects - before.full_rejects << "\n";
	f << "complete A sent to refinement: " << after.sent - before.sent << "\n";
	f << "notify_assignment calls: " << after.notify - before.notify << "\n";
	f << "\n-- Refinement (this cube) --\n";
	f << "complete A squares enumerated: " << count << "\n";
	f << "refinements found: " << after.refinements - before.refinements << "\n";
	f << "partial A candidates processed: " << after.partials_processed - before.partials_processed << "\n";
	f << "A candidates with no refinement: " << after.no_refinement - before.no_refinement << "\n";
	f << "pairs examined by filter: " << after.pairs_examined - before.pairs_examined << "\n";
	f << "pair rejects (swap): " << after.pair_swap_rejects - before.pair_swap_rejects << "\n";
	f << "pair rejects (A-stab): " << after.pair_stab_rejects - before.pair_stab_rejects << "\n";

	// The cube itself, as assignments of A cells: (row,col)=symbol for a positive literal, (row,col)!=symbol for a negative one.
	// In a split run the cube's literals come after the prefix (the parent cube(s)) that was also added as units.
	f << "\n-- Cube literals (A cells) --\n";
	vector<int> all_lits = g_cubePrefix;
	all_lits.insert(all_lits.end(), cube.begin(), cube.end());
	for (int lit : all_lits) {
		const int v = lit < 0 ? -lit : lit;
		if (isAVar(v)) {
			const int p = g_varPoint[v];
			f << "(" << p / order << "," << p % order << ")" << (lit > 0 ? "=" : "!=") << (int)g_varSym[v] << "\n";
		} else {
			f << "var " << lit << "\n";
		}
	}
	f << "\n-- CaDiCaL statistics (this cube's solver) --\n";
	}   // f is closed here, so the statistics below land after everything above

	// Solver::statistics() prints to stdout, so fd 1 is pointed at the report (append) for that one call and then restored.
	fflush(stdout);
	cout.flush();
	const int fd = open(path.c_str(), O_WRONLY | O_APPEND);
	if (fd < 0) {
		cerr << "[cubing] WARNING: cannot append CaDiCaL statistics to " << path << "\n";
		return;
	}
	const int saved = dup(fileno(stdout));
	dup2(fd, fileno(stdout));
	solver.statistics();
	fflush(stdout);
	dup2(saved, fileno(stdout));
	close(saved);
	close(fd);
}
#endif

// Solves one real cube on a copy of the base solver, with a fresh policy, like the non-cubed path in main(). Returns the number of complete A squares found in it.
template <typename Policy>
static long long solveOneCube(CaDiCaL::Solver& base_solver, const ExhaustiveSearchOptions& opts, const vector<int>& cube, int cube_index) {
	auto t0 = chrono::steady_clock::now();
	const long refinements_before = total_refinements;
	// State to roll back to if this cube times out (the cube is re-solved by a split run, so nothing from this attempt may stay in the totals or the output).
	const long skipped_before = skipped_partial_solutions;
	const long long pair_examined_before = g_pair_filter_examined;
#if WRITE_REFINEMENTS == 1
	const long long solutions_bytes_before = g_solutions_bytes;   // records are written whole (see write_solutions_record()), so this is always a record boundary
#endif
#if WRITE_CUBE_REPORTS == 1
	const CubeCounters counters_before = CubeCounters::now();
#endif

#if WRITE_PROOFS == 2
	ProofSizeTracer proof_size_tracer; // declared before `copy` so it outlives the solver
#endif

	CaDiCaL::Solver copy;

#if WRITE_PROOFS == 2
	// Connect while the solver is still unconfigured, before the cube's unit clauses are added, so every lemma of the solve is counted.
	copy.connect_proof_tracer(&proof_size_tracer, false);
#endif

#if WRITE_PROOFS == 1
	// Trace the DRAT proof before the cube's unit clauses are added, so the whole solve is covered.
	long long proof_length_field_pos = -1, proof_start_pos = -1;
	if (g_proof_blob_fp)
		proof_length_field_pos = begin_cube_proof_record(copy, (uint32_t)cube_index, proof_start_pos);
#endif

	base_solver.copy(copy);

	addCubeUnits(copy, cube);   // split prefix (if any) + the cube's own literals

	ExhaustiveSearch<Policy> propagator(&copy, opts, Policy());

	double create_elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
	total_cube_creation_time += create_elapsed;

	// CaDiCaL holds one terminator, so this one also has to honour SIGINT/SIGTERM (it does: see CubeTimeoutTerminator::terminate()).
	// The clock starts here, at the solve, not at the copy.
	CubeTimeoutTerminator term(effectiveCubeTimeout() > 0.0 ? effectiveCubeTimeout() : 1e300);
	copy.connect_terminator(&term);

	t0 = chrono::steady_clock::now();
	const int solve_result = copy.solve();
	copy.disconnect_terminator();
	double solve_elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
	total_cube_solve_time += solve_elapsed;

	// Only a real timeout counts: a stop request also gives result 0 but leaves term.hit false. A solve that finished (10/20) is never marked.
	const bool timed_out = (solve_result == 0 && term.hit && !g_stop_requested);

#if WRITE_PROOFS == 1
	if (g_proof_blob_fp)
		end_cube_proof_record(copy, proof_length_field_pos, proof_start_pos);
#endif

 	long long count = propagator.get_solution_count();

#if WRITE_CUBE_REPORTS == 1
	writeCubeReport(cube_index, cube, solve_result, count, create_elapsed, solve_elapsed, copy,
					counters_before, CubeCounters::now(), timed_out);
#endif

	// Result 0 that is not a timeout is a stop request (SIGINT/SIGTERM): the solve was cut short, the cube is NOT finished.
	const bool interrupted = (solve_result == 0 && !timed_out);

	if (timed_out || interrupted) {
#if WRITE_PROOFS == 1
		// An unfinished solve has no complete DRAT proof; drop its record so the blob only ever holds proofs of finished cubes.
		if (g_proof_blob_fp && proof_length_field_pos >= 0) {
			const long long record_start = proof_length_field_pos - (long long)sizeof(uint32_t);   // the record begins with the 4-byte cube index
			std::fflush(g_proof_blob_fp);
			if (ftruncate(fileno(g_proof_blob_fp), (off_t)record_start) != 0)
				cerr << "[cubing] WARNING: cannot cut cube " << cube_index << "'s unfinished proof out of " << proof_blob_path << "\n";
			std::fseek(g_proof_blob_fp, record_start, SEEK_SET);
		}
#endif
#if WRITE_PROOFS == 2
		std::cout.flush();
		copy.disconnect_proof_tracer(&proof_size_tracer);
		std::fflush(stdout);
#endif
	}

	if (interrupted) {
		// Deliberately NOT a "[cubing] Cube <i> (" line: that line means "cube i is finished" to the runner (resume point) and to summarize_dynamic.sh (per-cube
		// results). The cube has to be solved again on resume. Its pairs found so far stay in the solutions file; the repeat finds them again, and the
		// summary removes the duplicates.
		cerr << "[cubing] Interrupted in cube " << cube_index << " (" << cube.size() << " lits) after " << solve_elapsed << "s: NOT finished, it will be solved again on resume ("
			 << (total_refinements - refinements_before) << " refinements so far stay in the solutions file)\n";
		return count;
	}

	if (timed_out) {
		// Mark the cube as split and discard everything this attempt produced, so the split run that re-solves it does not double count:
		//  - counters back to their value before the attempt;
		//  - the solutions records it wrote are cut off the file (the proof record was cut above).
		// Dynamic-clause records are kept: they are automorphism-justified blocks that are valid on their own. The CaDiCaL/propagator statistics
		// (partial A calls, rejects, timings) and the refinement time still include the work spent on this cube.
		total_refinements          = refinements_before;
		skipped_partial_solutions  = skipped_before;
		g_pair_filter_examined     = pair_examined_before;
#if WRITE_REFINEMENTS == 1
		if (!solutions_truncate_to(solutions_bytes_before))
			cerr << "[cubing] WARNING: cannot cut cube " << cube_index << "'s records out of " << g_solutions_path << " (errno " << errno
				 << ") -- the file may contain pairs of this cube that the split run will also write\n";
#endif
		g_splitMarkedCubes.push_back({cube_index, (int)cube.size(), solve_elapsed});
		// One machine-readable line (key=value), again not starting with "[cubing] Cube <i> (": see above. The runner reads it to know the cube is handled
		// (do not retry it) but not solved (the template is not complete until its split is).
		cerr << "[split-mark] cube=" << cube_index << " lits=" << cube.size() << " solve_s=" << solve_elapsed << " timeout_s=" << effectiveCubeTimeout()
			 << " depth=" << g_splitChain.size() << " cube_hash=" << hashCube(cube) << "\n";
		cerr << "[cubing] Cube " << cube_index << " exceeded the " << effectiveCubeTimeout() << "s limit and is marked to be split: skipped, its partial results are discarded. "
			 << "Re-cube it with --split " << cube_index << ":<r>.\n";
		return 0;
	}

#if WRITE_PROOFS == 2
 	cerr << "[cubing] Cube " << cube_index << " (" << cube.size() << " lits): " << count
 		 << " complete A squares, took " << solve_elapsed << "/" << total_cube_solve_time
		 << "s solve (" << create_elapsed << "/" << total_cube_creation_time << "s create), " 
		 << (total_refinements - refinements_before) << " refinements, proof size: " << proof_size_tracer.bytes() << " bytes\n";
	std::cout.flush();
	copy.disconnect_proof_tracer(&proof_size_tracer);
	std::fflush(stdout);
#else
 	cerr << "[cubing] Cube " << cube_index << " (" << cube.size() << " lits): " << count
 		 << " complete A squares, took " << solve_elapsed << "/" << total_cube_solve_time
		 << "s solve (" << create_elapsed << "/" << total_cube_creation_time << "s create), " << (total_refinements - refinements_before) << " refinements\n";
#endif
	return count;
}

// Generates the cubes (or reuses the cubes file already on disk), then solves cubes [CUBE_START, CUBE_END) in sequence. Returns the total number of complete A squares found, comparable to the non-cubed path's count.
template <typename Policy>
static long long runCubedSearch(CaDiCaL::Solver& base_solver, const ExhaustiveSearchOptions& opts, const string& parent_dir) {
	int display_r = CUBE_R_PARAM < 0 ? -CUBE_R_PARAM : CUBE_R_PARAM;
	cerr << "[cubing] Generating cubes via march_cu (path=" << g_march_cu_path
		 << ", -r=" << display_r << ", -m=" << g_cubeMaxVar << " [cubing on " << g_cubeVarsTag << "]";
	if (CUBE_LIMIT > 0) cerr << ", -l=" << CUBE_LIMIT;
	cerr << ")\n";
	if (g_isSplitRun) {
		cerr << "[split] SPLIT RUN: re-cubing";
		for (const SplitLevel& L : g_splitChain) cerr << " cube " << L.cube << " (r=" << absInt(L.r) << ")";
		cerr << " of root r=" << absInt(g_rootR) << "; " << g_cubePrefix.size() << " prefix literals; the cube numbers below are sub-cube numbers.\n";
		cerr << "[split] The run that produced the parent cubes marked cube " << g_splitChain.back().cube << " as split and did not count it, so these sub-cubes complete it.\n";
	}

	vector<vector<int>> cubes = generateCubes(base_solver, parent_dir);

	if (cubes.empty()) {
		cerr << "[cubing] No cubes generated (formula UNSAT during cubing, or march_cu error).\n";
		return 0;
	}

	int cube_amount = (int)cubes.size();
	for (int s : CUBE_SKIP)
		if (s < 0 || s >= cube_amount)
			cerr << "[cubing] WARNING: --skip-cube " << s << " is outside 0.." << (cube_amount - 1) << " and has no effect.\n";
	int cube_start = max(0, CUBE_START);
	int cube_end   = (CUBE_END > 0) ? min(CUBE_END, cube_amount) : cube_amount;

	int interval = max(1, min(2000, (cube_end - cube_start) / 10));
	auto wall_start = chrono::steady_clock::now();

	long long raw_solution_count = 0;
	cerr << "[cubing] Solving cubes " << cube_start << ".." << (cube_end - 1) << " of " << cubes.size() << " total:\n";
	for (int i = cube_start; i < cube_end; ++i) {
		if (CUBE_SKIP.count(i)) {
			cerr << "[cubing] Skipping cube " << i << " (--skip-cube)\n";
			continue;
		}
		if (g_deadlineEpoch > 0) {
			// A cube may take up to its full timeout; one that cannot finish before the deadline is not started, instead of being cut off and done again from scratch in the next job.
			const double left = (double)g_deadlineEpoch - (double)chrono::duration_cast<chrono::seconds>(chrono::system_clock::now().time_since_epoch()).count();
			if (left < effectiveCubeTimeout()) {
				g_deadlineReached = true;
				cerr << "[cubing] Deadline: not starting cube " << i << " (" << (long long)left << "s left, a cube may take up to " << effectiveCubeTimeout()
					 << "s); the next job continues at cube " << i << ".\n";
				break;
			}
		}
		raw_solution_count += solveOneCube<Policy>(base_solver, opts, cubes[i], i);

		// Checked only after solveOneCube() and its records have fully finished: no new cube starts after a stop request, and the cube in flight is never cut off.
		if (g_stop_requested) {
			cerr << "[cubing] Stop requested (signal " << (int)g_stop_signal << ") after cube " << i << "/" << (cube_end - 1) << "; finishing up, no further cubes will be started.\n";
			cerr.flush();
			flush_output();
			break;
		}

		if ((i - cube_start) % interval == 0) {
			long long done = i - cube_start + 1;
			double avg_solve  = total_cube_solve_time / (double)done;
			double avg_create = total_cube_creation_time / (double)done;
			cerr << "[cubing] " << (i + 1) << "/" << cubes.size() << ": average solve=" << avg_solve << "s, average create=" << avg_create
				 << "s, ETA=" << (cube_end - cube_start - done) * (avg_solve + avg_create) << "s\n";
			cerr.flush();
		}
	}

	double total_elapsed = chrono::duration<double>(chrono::steady_clock::now() - wall_start).count();
	cerr << "[cubing] Cube-solving wall time: " << total_elapsed << "s, " << raw_solution_count << " complete A squares\n";
	return raw_solution_count;
}

// -----------------------------------------------------------------------------
// Program entry point
// -----------------------------------------------------------------------------
int main(int argc, char* argv[]) {
	install_stop_handler(); // SIGINT/SIGTERM only set a flag; see partial_solution_refinement.cpp

	if (argc < 2) {
		cerr << "Usage: " << argv[0] << " <template.txt | TEMPLATE_ID> [--bin <templates.bin>] [--set name=value ...]\n";
		cerr << "       [--r <r_param>] [--cube-start <i>] [--cube-end <j>] [--cube-limit <n>] [--job-id <id>] [--march-cu <path>]\n";
		cerr << "       [--cube-vars <A|B|C|AB|AC|BC|ABC>]  variable blocks march_cu may branch on (default A); only used with --r\n";
		cerr << "       A numeric first argument selects that record of the packed binary template file\n";
		cerr << "       (default " << default_binary_file << "); anything else is read as a text template.\n";
		cerr << "       --r enables march_cu cube splitting. r is fixed (default 100, 40 for splits), there is no tuning.\n";
		cerr << "       Cubes are cached as t<template>-r<r>-m<m>.cubes in the template output directory and reused when the file is populated.\n";
		cerr << "       Without --r the whole formula is solved in one pass.\n";
		cerr << "       [--cube-timeout <seconds>]  a cube not solved within this time is marked as split, skipped and listed in the final report (default 3600, 0 = no limit)\n";
		cerr << "       [--max-split-depth <n>] splits may nest this deep (default 2); a run at that depth has no cube timeout\n";
		cerr << "       [--deadline <unix seconds>]  do not start a cube that cannot use its full timeout before this time; refused at startup if it cannot fit one cube\n";
		cerr << "       [--expect-cubes-hash <h>] [--expect-cube-hash <h>]  stop if the cubes file / the split cube is not the one a previous job logged (\"[cubes] ... hash=\", \"[split-mark] ... cube_hash=\")\n";
		cerr << "       [--skip-cube <i[,j,...]>]  do not solve these cubes (repeatable); use it in the run whose cube i is solved by a split instead\n";
		cerr << "       [--split <cube>[:<r>]]  SPLIT RUN: re-cube cube <cube> of the cubing identified by --r (the cubes file must exist) instead of solving the rest.\n";
		cerr << "           r defaults to 40 and is used as given (an existing cubes file is reused). Repeat to split a cube of a split (outermost first);\n";
		cerr << "           the earlier r values and --r must match the runs that produced the files. Sub-cubes are numbered from 0;\n";
		cerr << "           --cube-start/--cube-end/--skip-cube then refer to sub-cubes. Needs --r. --job-id gets a split tag appended so outputs do not overwrite the parent's.\n";
		return 1;
	}

	string template_arg  = argv[1];
	string binary_file   = default_binary_file;
	bool cubing_enabled  = false;
	vector<pair<string, int>> solver_overrides;
	string cube_vars = "A";
	for (int i = 2; i < argc; ++i) {
		const string arg = argv[i];
		auto value = [&]() -> const char* {
			if (i + 1 >= argc) {
				cerr << "Missing value for " << arg << "\n";
				return nullptr;
			}
			return argv[++i];
		};

		const char* v = nullptr;
		if (arg == "--bin") {
			if (!(v = value())) return 1;
			binary_file = v;
		} else if (arg == "--r") {
			if (!(v = value())) return 1;
			CUBE_R_PARAM = atoi(v);
			cubing_enabled = true;
		} else if (arg == "--cube-vars") {
			if (!(v = value())) return 1;
			cube_vars = v;
		} else if (arg == "--cube-start") {
			if (!(v = value())) return 1;
			CUBE_START = atoi(v);
		} else if (arg == "--cube-end") {
			if (!(v = value())) return 1;
			CUBE_END = atoi(v);
		} else if (arg == "--cube-limit") {
			if (!(v = value())) return 1;
			CUBE_LIMIT = atoi(v);
		} else if (arg == "--job-id") {
			if (!(v = value())) return 1;
			JOB_ID = v;
		} else if (arg == "--march-cu") {
			if (!(v = value())) return 1;
			g_march_cu_path = v;
		} else if (arg == "--max-split-depth") {
			if (!(v = value())) return 1;
			g_maxSplitDepth = atoi(v);
			if (g_maxSplitDepth < 0) { cerr << "Bad --max-split-depth: " << v << "\n"; return 1; }
		} else if (arg == "--deadline") {
			if (!(v = value())) return 1;
			g_deadlineEpoch = atoll(v);
		} else if (arg == "--expect-cubes-hash") {
			if (!(v = value())) return 1;
			g_expectCubesHash = v;
		} else if (arg == "--expect-cube-hash") {
			if (!(v = value())) return 1;
			g_expectCubeHash = v;
		} else if (arg == "--cube-timeout") {
			if (!(v = value())) return 1;
			CUBE_SOLVE_TIMEOUT_SECONDS = atof(v);
			if (CUBE_SOLVE_TIMEOUT_SECONDS < 0.0) {
				cerr << "Bad --cube-timeout value (seconds, 0 disables): " << v << "\n";
				return 1;
			}
		} else if (arg == "--skip-cube") {
			if (!(v = value())) return 1;
			istringstream ss(v);
			string tok;
			while (getline(ss, tok, ',')) {
				if (tok.empty() || tok.find_first_not_of("0123456789") != string::npos) {
					cerr << "Bad --skip-cube value (expected non-negative cube numbers, comma separated): " << v << "\n";
					return 1;
				}
				CUBE_SKIP.insert(atoi(tok.c_str()));
			}
		} else if (arg == "--split") {
			if (!(v = value())) return 1;
			const string cr = v;
			const size_t colon = cr.find(':');
			const string cube_part = colon == string::npos ? cr : cr.substr(0, colon);
			const string r_part    = colon == string::npos ? string() : cr.substr(colon + 1);
			if (cube_part.empty() || cube_part.find_first_not_of("0123456789") != string::npos ||
				r_part.find_first_not_of("-0123456789") != string::npos) {
				cerr << "Bad --split argument (expected <cube> or <cube>:<r>, e.g. 37 or 37:40): " << cr << "\n";
				return 1;
			}
			const int split_r = r_part.empty() ? 0 : atoi(r_part.c_str());
			g_splitChain.push_back({atoi(cube_part.c_str()), split_r == 0 ? CUBE_SPLIT_R : split_r});   // r defaults to CUBE_SPLIT_R
			cubing_enabled = true;
		} else if (arg == "--set") {
			if (!(v = value())) return 1;
			string kv = v;
			size_t eq = kv.find('=');
			if (eq == string::npos) {
				cerr << "Bad --set argument (expected name=value): " << kv << "\n";
				return 1;
			}
			solver_overrides.push_back({kv.substr(0, eq), atoi(kv.substr(eq + 1).c_str())});
		} else {
			cerr << "Unrecognized argument: " << arg << "\n";
			return 1;
		}
	}

	if (CUBE_R_PARAM == 0) CUBE_R_PARAM = CUBE_ROOT_R;   // --r 0 or no --r: the fixed first-pass value

	// Split run: --r names the root cubing, the last --split's r becomes the r used for this run's cubing (CUBE_R_PARAM), and the earlier ones only locate files.
	if (!g_splitChain.empty()) {
		if (!cubing_enabled) {
			cerr << "--split needs --r <r of the cubing that holds the cube to split> (a negative value reuses its file).\n";
			return 1;
		}
		if (CUBE_R_PARAM == 0) {
			cerr << "--split needs a non-zero --r: it is part of the parent cubes file name.\n";
			return 1;
		}
		g_isSplitRun = true;
		g_rootR = CUBE_R_PARAM;
		CUBE_R_PARAM = g_splitChain.back().r;
		if ((int)g_splitChain.size() > g_maxSplitDepth) {
			cerr << "--split chain of " << g_splitChain.size() << " levels is deeper than --max-split-depth " << g_maxSplitDepth << ".\n";
			return 1;
		}
	}

	// Without a cube timeout (a run at --max-split-depth, or --cube-timeout 0) there is no known time a cube needs, so "can it finish before the deadline" has no answer.
	// The deadline is then ignored: cubes keep starting until the scheduler's SIGTERM, which stops the one in flight (it is solved again by the next job).
	if (g_deadlineEpoch > 0 && effectiveCubeTimeout() <= 0.0) {
		cerr << "[setup] --deadline ignored: this run has no cube timeout (maximum split depth reached or --cube-timeout 0).\n";
		g_deadlineEpoch = 0;
	}

	// A deadline too close to start even one cube that can use its whole timeout would make every job of the template stop at once without solving anything,
	// and the scheduler would resubmit it forever. Refuse it here instead. (600s covers setup: candidate lines, CNF, tables.)
	if (cubing_enabled && g_deadlineEpoch > 0 && effectiveCubeTimeout() > 0.0) {
		const long long now_s = (long long)chrono::duration_cast<chrono::seconds>(chrono::system_clock::now().time_since_epoch()).count();
		const double left = (double)(g_deadlineEpoch - now_s);
		if (left < effectiveCubeTimeout() + 600.0) {
			cerr << "FATAL: only " << (long long)left << "s until --deadline, but one cube may take " << effectiveCubeTimeout() << "s plus about 600s of setup. "
				 << "Give the job more time or lower --cube-timeout.\n";
			return 1;
		}
	}

	// An all-digit first argument is a record index into templates.bin; anything else is the path of a text template.
	const bool from_binary = !template_arg.empty() && template_arg.find_first_not_of("0123456789") == string::npos;

	string template_path; // empty when the template did not come from a text file
	string template_source;
	if (from_binary) {
		TEMPLATE_ID = atoi(template_arg.c_str());
		g_templateTag = to_string(TEMPLATE_ID);
		template_source = binary_file + "#" + to_string(TEMPLATE_ID);
		cerr << "[setup] Loading template " << TEMPLATE_ID << " from " << binary_file << "\n";
		if (!readTemplateBinary(binary_file, TEMPLATE_ID)) return 1;
	} else {
		template_path = template_arg;
		{
			string stem = std::filesystem::path(template_path).stem().string();
			g_templateTag = stem.empty() ? string("adhoc") : stem;
		}
		template_source = template_path;
		if (!readTemplateFile(template_path)) return 1;
	}

	loadTemplateAutomorphisms(template_path, binary_file, TEMPLATE_ID);
	cout << "order=" << order << "\n";
	cout << "template=" << template_source << "\n";
	if (from_binary)
		cout << "template_id=" << TEMPLATE_ID << "\n";
	cout << "refinement engine=" << (SATREFINEMENT ? "SAT exact cover" : "custom exact cover") << "\n";
	cout << "proof engine = " << (WRITE_PROOFS == 0 ? "no proofs" : (WRITE_PROOFS == 1 ? "DRAT proof per cube" : "internal LRAT proof check and DRAT proof size per cube")) << "\n";
	cout << "relation type=4^2 2^3 (44222): Q, Z searched, two relational lines of Pi4 encoded\n";
	cout << "cubing: " << (cubing_enabled ? "ON" : "OFF") << "\n";
	if (cubing_enabled) {
		cout << "  r_parameter: " << CUBE_R_PARAM << "\n";
		cout << "  cube_start: " << CUBE_START << "\n";
		cout << "  cube_end: " << (CUBE_END > 0 ? to_string(CUBE_END) : string("(all)")) << "\n";
		if (CUBE_LIMIT > 0) cout << "  cube_limit: " << CUBE_LIMIT << "\n";
		if (!JOB_ID.empty()) cout << "  job_id: " << JOB_ID << "\n";
		cout << "  march_cu: " << g_march_cu_path << "\n";
		cout << "  split_run: " << (g_isSplitRun ? "YES" : "no") << "\n";
		if (g_isSplitRun) {
			cout << "  split_root_r: " << absInt(g_rootR) << "\n";
			for (size_t j = 0; j < g_splitChain.size(); ++j)
				cout << "  split_level_" << j << ": cube " << g_splitChain[j].cube << ", r " << g_splitChain[j].r << (j + 1 == g_splitChain.size() ? " (this run)" : "") << "\n";
		}
		if (!CUBE_SKIP.empty()) {
			cout << "  skip_cubes:";
			for (int s : CUBE_SKIP) cout << " " << s;
			cout << "\n";
		}
	}

	setupVariableLayout(cube_vars);   // must precede everything that calls var()/lvar() or reads g_varPoint
	if (cubing_enabled) {
		cout << "  cube_vars: " << g_cubeVarsTag << " (march_cu -m " << g_cubeMaxVar << ")\n";
		if (g_cubeVarsTag != "A")
			cerr << "[setup] WARNING: cubing on " << g_cubeVarsTag << " (not A alone): the same A can occur in several cubes, so A counts and written pairs may contain duplicates. Use for timing comparisons only.\n";
	}
	buildCanonicalOrder();
	setupAOnlyGenerators();
	setupPairGenerators();
	g_pair_filter = &pairLevelAccept;

	CaDiCaL::Solver solver;
	solver.set("binary", 1);
	solver.set("report", 0);
	solver.set("inprocessing", 0);
	solver.set("factorcheck", 0);
	solver.set("factor", 0);
	solver.set("checkwitness", 0); // we never have a SAT result from a solve due to exhaustive search, slightly lowers memory usage
	solver.set("checkfailed", 0);  // we never use assumptions, halves memory usage
#if WRITE_PROOFS == 2
	// Internal LRAT checking
	solver.set("check", 1);
	solver.set("checkproof", 2);
#endif
	for (auto& [name, value] : solver_overrides) {
		bool ok = solver.set(name.c_str(), value);
		cerr << "solver.set(\"" << name << "\", " << value << ") -> " << (ok ? "ok" : "REJECTED (bad name or out of range)") << "\n";
		if (!ok) return 1;
	}

	// g_rootDir is the template's own directory (stage 1). A split run works in <root>/splits/s<cube>[/splits/s<cube>...], created here; its parent cubes files
	// are read from the ancestor directories, so they can be checked before the slow setup.
	g_rootDir = makeOutputDir(from_binary, TEMPLATE_ID, template_path);
	string output_dir = nodeDir(g_splitChain.size());
	if (g_isSplitRun) {
		std::error_code mk_ec;
		std::filesystem::create_directories(output_dir, mk_ec);
		if (mk_ec) { cerr << "Cannot create " << output_dir << ": " << mk_ec.message() << "\n"; return 1; }
	}
	if (cubing_enabled && g_isSplitRun && !loadSplitPrefix()) return 1;

	cerr << "[setup] Building CNF...\n";
	cerr.flush();
	auto ts1 = chrono::steady_clock::now();
	buildFormula(solver);
	cerr << "[setup] CNF complete in " << chrono::duration<double>(chrono::steady_clock::now() - ts1).count() << "s\n";

	// Candidate lines and intersection tables for the refinement engine.
	// All three frequency squares: the candidate-line weights count the relational lines through a cell, including those of Pi4.
	vector<vector<vector<int>>> refinementTemplate(NUM_FREQ_SQUARES, vector<vector<int>>(order, vector<int>(order, 0)));
	for (int sq = 0; sq < NUM_FREQ_SQUARES; ++sq)
		for (int r = 0; r < order; ++r)
			for (int c = 0; c < order; ++c)
				refinementTemplate[sq][r][c] = TEMPLATE_F[sq][r][c];

	cerr << "[setup] Prebuilding refinement candidate structures...\n";
	cerr.flush();
	string refinement_id = (from_binary ? ("template_dynamic_" + to_string(TEMPLATE_ID)) : "template_dynamic") + "_" + JOB_ID;
	cerr << "[setup] Output directory: " << output_dir << "\n";
	if (setup(refinementTemplate, output_dir, refinement_id) != 0) {
		cerr << "FATAL: refinement setup failed.\n";
		return 1;
	}
	writeDynamicClausesHeader();
	cerr << "[setup] Dynamic clauses log: " << dynamic_clauses_path << "\n";
	cerr << "[setup] Refinement candidate structures ready: A-lines=" << count_A << ", B-lines=" << count_B << "\n";
	cerr << "[search] Entering exhaustive SAT search...\n";
	cerr.flush();

	auto t0 = chrono::steady_clock::now();
	long long raw_solution_count = 0;

	// Observe A only, in canonical cell order.
	vector<int> observed;
	observed.reserve(order * order * order);
	for (int idx = 0; idx < NCELLS; ++idx) {
		auto [r, c] = canonicalCells[idx];
		for (int s = 0; s < order; ++s)
			observed.push_back(var(0, r, c, s));
	}

	ExhaustiveSearchOptions opts;
	opts.to_observe = observed;
	opts.only_neg = true;
	opts.can_forget = true;

	for (int v : observed)
		solver.freeze(v);

	if (cubing_enabled) {
		// Split run: g_cubePrefix (loaded above, before the CNF was built) becomes unit clauses of every formula this run cubes or solves.
		raw_solution_count = runCubedSearch<DynamicAOnlyPolicy>(solver, opts, output_path);
	} else {
		ExhaustiveSearch<DynamicAOnlyPolicy> propagator(&solver, opts, DynamicAOnlyPolicy());

		solver.connect_terminator(&g_signal_terminator);

		g_search_running.store(true, std::memory_order_relaxed);
		std::thread heartbeat(searchHeartbeat, 30.0);
		auto solve_t0 = chrono::steady_clock::now();

		solver.solve();
		solver.disconnect_terminator();

		double solve_elapsed = chrono::duration<double>(chrono::steady_clock::now() - solve_t0).count();

		g_search_running.store(false, std::memory_order_relaxed);
		heartbeat.join();

		cerr << "[search] solver.solve() returned after " << solve_elapsed << "s\n";
		raw_solution_count = propagator.get_solution_count();
	}

	cout << "\n===== A/refinement enumeration =====\n";
	if (g_stop_requested)
		cout << "*** RUN INTERRUPTED (signal " << (int)g_stop_signal << ") -- results below are partial/incomplete ***\n";
	if (g_deadlineReached)
		cout << "*** RUN STOPPED AT THE DEADLINE -- cubes from the one named in the log onward still have to be solved ***\n";
	if (!g_splitMarkedCubes.empty()) {
		cout << "*** RUN HAS SPLIT CUBES ***\n";
		cout << g_splitMarkedCubes.size() << " cube(s) exceeded " << effectiveCubeTimeout() << "s, were skipped and are NOT included in the results below. Split cubes (cube numbers of this run's cubes file):";
		for (const SplitMarkedCube& m : g_splitMarkedCubes) cout << " " << m.index;
		cout << "\n";
	}
	if (g_isSplitRun)
		cout << "*** THIS RUN IS A SPLIT RUN (sub-cubes of cube " << g_splitChain.back().cube << ") -- complete only together with the parent run ***\n";
	cout << "Complete A squares enumerated: " << raw_solution_count << "\n";
	cout << "Refinements found: " << total_refinements << "\n";
	cout << "Partial A candidates processed: " << partial_count << "\n";
	cout << "A candidates with no refinement: " << skipped_partial_solutions << "\n";
	cout << "\n----- A-only dynamic pruning stats -----\n";
	cout << "is_partial_solution calls: " << g_a_partial_calls.load(std::memory_order_relaxed) << "\n";
	cout << "Partial A branches rejected early: " << g_a_partial_rejects.load(std::memory_order_relaxed) << "\n";
	cout << "Complete A models seen: " << g_a_full_models.load(std::memory_order_relaxed) << "\n";
	cout << "Complete A rejected at full-grid check (missed by partial pruning): " << g_a_full_rejects.load(std::memory_order_relaxed) << "\n";
	cout << "Complete A sent to refinement engine: " << g_a_sent_to_refinement.load(std::memory_order_relaxed) << "\n";
	cout << "Dynamic clause records logged: " << g_dynamic_clause_lines.load(std::memory_order_relaxed) << " (" << g_dynamic_clause_bytes.load(std::memory_order_relaxed) << " bytes incl. header, " << dynamic_clauses_path << ")\n";
	cout << "Dynamic clause repeats skipped: " << g_dynamic_clause_dups.load(std::memory_order_relaxed)
		 << " (dedup table " << (g_dynamicDedup.bytes() >> 10) << " KiB for " << g_dynamicDedup.used << " records, cap " << DYNAMIC_DEDUP_MAX_MB << " MiB"
		 << (g_dynamicDedup.full ? ", CAP REACHED: later repeats are written again" : "") << ")\n";
	long long partial_calls = g_a_partial_calls.load(std::memory_order_relaxed);
	if (partial_calls > 0) {
		cout << "Partial reject rate: " << (100.0 * g_a_partial_rejects.load(std::memory_order_relaxed) / partial_calls) << "%\n";
		cout << "Mean known prefix at call: " << ((double)g_a_prefix_sum.load(std::memory_order_relaxed) / partial_calls) << " / " << NCELLS << " cells\n";
	}
	long long full_models = g_a_full_models.load(std::memory_order_relaxed);
	if (full_models > 0)
		cout << "Complete-A symmetry block rate: " << (100.0 * g_a_full_rejects.load(std::memory_order_relaxed) / full_models) << "%\n";
	printRejectionSummary(cout);

	cout << "\n----- Refinement timings -----\n";
	cout << "Total wall time (incl. setup): " << chrono::duration<double>(chrono::steady_clock::now() - start_time).count() << "s\n";
	cout << "Search-step elapsed: " << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
#if TRACK_TIME == 1
	cout << "Refinement candidate discovery time: " << candidate_find_time << "s\n";
	cout << "Refinement precompute time: " << precompute_time << "s\n";
	cout << "Refinement line-intersection time: " << total_line_intersection_time << "s\n";
	cout << "Refinement exact-cover solve time: " << total_refinement_solve_time << "s\n";
	cout << "Refinement early-blocking time: " << total_refinement_early_blocking << "s\n";
	cout << "Refinement total time: " << candidate_find_time + precompute_time + total_line_intersection_time + total_refinement_solve_time + total_refinement_early_blocking << "s\n";
#endif

#if TRACK_TIME == 1
	{
		double is_partial_s = g_a_is_partial_ns.load(std::memory_order_relaxed) / 1e9;
		double minimize_s   = g_a_minimize_ns.load(std::memory_order_relaxed) / 1e9;
		double operator_s   = g_a_operator_ns.load(std::memory_order_relaxed) / 1e9;

		cout << "\n----- Dynamic policy timings -----\n";
		cout << "is_partial_solution() total time: " << is_partial_s << "s\n";
		cout << "  of which B-feasibility check: " << (g_a_bfeas_ns.load(std::memory_order_relaxed) / 1e9) << "s\n";
		cout << "minimize() total time: " << minimize_s << "s\n";
		cout << "operator() total time (full-grid check + refinement handoff): " << operator_s << "s\n";
		cout << "Dynamic policy total (excl. notify_assignment and refinement): " << is_partial_s + minimize_s + operator_s << "s\n";
	}
#endif

	if (cubing_enabled) {
		cout << "\n----- Cubing -----\n";
		cout << "Cubes generated: " << cube_count << "\n";
		if (g_isSplitRun) {
			cout << "SPLIT RUN: sub-cubes of cube " << g_splitChain.back().cube << " (depth " << g_splitChain.size() << "), " << g_cubePrefix.size() << " prefix literals. "
				 << "Complete only together with a run of the parent cubing that skips cube " << g_splitChain.back().cube << ".\n";
		}
		if (!CUBE_SKIP.empty()) {
			cout << "Skipped cubes:";
			for (int s : CUBE_SKIP) cout << " " << s;
			cout << "\n";
		}
		cout << "Cube solve timeout: " << (effectiveCubeTimeout() > 0.0 ? to_string(effectiveCubeTimeout()) + "s" : string("none"))
			 << (CUBE_SOLVE_TIMEOUT_SECONDS > 0.0 && effectiveCubeTimeout() == 0.0 ? " (maximum split depth " + to_string(g_maxSplitDepth) + " reached: this run cannot be split further)" : string()) << "\n";
		if (!g_splitMarkedCubes.empty()) {
			cout << "*** RUN HAS SPLIT CUBES ***\n";
			cout << "Split cubes (" << g_splitMarkedCubes.size() << "), skipped in this run, to be re-cubed:\n";
			for (const SplitMarkedCube& m : g_splitMarkedCubes)
				cout << "  cube " << m.index << ": " << m.literals << " literals, stopped after " << m.seconds << "s"
					 << "  ->  --split " << m.index << ":<r>" << "\n";
			cout << "Cubes solved to completion plus these split cubes make up the whole cube list; this run's totals cover only the former.\n";
			if (g_isSplitRun)
				cout << "(These are sub-cube numbers; to split one of them, repeat --split for the whole chain and add \"<sub-cube>:<r>\" last.)\n";
		}
		int final_r = CUBE_R_PARAM < 0 ? -CUBE_R_PARAM : CUBE_R_PARAM;
		cout << "Final r_parameter: " << final_r << "\n";
		cout << "Cube generation time (march_cu, last invocation): " << total_cube_gen_time << "s\n";
		cout << "Cube solver-copy/creation time (real cubes only): " << total_cube_creation_time << "s\n";
		cout << "Cube solve time (real cubes only): " << total_cube_solve_time << "s\n";
	}

	std::fflush(stdout);
	std::fflush(stderr);
	std::cout.flush();
	std::cerr.flush();
	flush_output();
	close_solutions();
	close_dynamic_clauses();
	close_proof_blob();

	// 128 + signal if the run was cut short by SIGINT/SIGTERM, so wrapper scripts can tell an incomplete template from a clean one via $?.
	return stop_exit_code();
}