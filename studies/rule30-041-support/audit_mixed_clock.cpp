// Independent validator for the exact ranks and responses in MixedClock.lean.
// Uses a cell-by-cell local rule and forward/backward reachability, without
// Tarjan SCCs or the generator's historical observation-union propagation.
// Build/run through audit_mixed_clock.py. The input gives one response mask
// per rank and macro, using the exact generated Lean data.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

int main(int argc, char **argv) {
  if (argc != 2) return 10;
  ifstream f(argv[1]);
  int w, k, nc;
  if (!(f >> w >> k >> nc) || w != 14 || k != 3 || nc <= 0) return 11;
  int n = 1 << w;
  vector<string> words(k);
  for (auto &x : words) f >> x;
  vector<int> rank(n);
  for (auto &x : rank) {
    f >> x;
    if (x < 0 || x >= nc) return 12;
  }
  vector<vector<uint64_t>> prescribed(nc, vector<uint64_t>(k));
  for (auto &r : prescribed) for (auto &x : r) f >> x;
  if (!f) return 13;
  vector<vector<uint64_t>> observed(nc, vector<uint64_t>(2 * k));

  array<array<vector<int>, 2>, 2> tr;
  for (int c = 0; c < 2; c++) for (int e = 0; e < 2; e++) {
    tr[c][e].resize(n);
    for (int x = 0; x < n; x++) {
      int y = 0;
      for (int j = 0; j < w; j++) {
        bool l = j == 0 ? bool(c) : bool((x >> (j - 1)) & 1);
        bool m = (x >> j) & 1;
        bool r = j == w - 1 ? bool(e) : bool((x >> (j + 1)) & 1);
        if (l != (m || r)) y |= 1 << j;
      }
      tr[c][e][x] = y;
    }
  }

  vector<int> seen(n), good(n);
  int stamp = 0, gstamp = 0;
  uint64_t edges = 0, same = 0, paths_with_same = 0;
  for (int s = 0; s < n; s++) for (int a = 0; a < k; a++) {
    const auto &word = words[a];
    int L = word.size();
    if (L == 0 || L > 63 || word.find_first_not_of("01") != string::npos) return 14;
    vector<vector<int>> reachable(L + 1);
    reachable[0] = {s};
    for (int t = 0; t < L; t++) {
      ++stamp;
      int c = word[t] - '0';
      for (int x : reachable[t]) for (int e = 0; e < 2; e++) {
        int y = tr[c][e][x];
        if (seen[y] != stamp) {
          seen[y] = stamp;
          reachable[t + 1].push_back(y);
        }
      }
    }
    edges += reachable[L].size();
    ++gstamp;
    bool any = false;
    for (int y : reachable[L]) {
      if (rank[y] > rank[s]) {
        cerr << "RANK FAILURE " << s << " " << a << " " << y << "\n";
        return 1;
      }
      if (rank[y] == rank[s]) {
        good[y] = gstamp;
        ++same;
        any = true;
      }
    }
    if (!any) continue;
    ++paths_with_same;
    // Keep precisely the states on a complete path ending at equal rank.
    for (int t = L - 1; t >= 0; t--) {
      int c = word[t] - '0';
      vector<int> prev;
      for (int x : reachable[t]) {
        if (good[tr[c][0][x]] == gstamp || good[tr[c][1][x]] == gstamp) {
          prev.push_back(x);
          if (!c) observed[rank[s]][2 * a + ((x & 1) ? 0 : 1)] |= uint64_t(1) << t;
        }
      }
      ++gstamp;
      for (int x : prev) good[x] = gstamp;
    }
    if (good[s] != gstamp) return 2;
  }

  int nonzero = 0;
  for (int c = 0; c < nc; c++) {
    bool any = false;
    for (int a = 0; a < k; a++) {
      if (observed[c][2 * a] & observed[c][2 * a + 1]) {
        cerr << "AMBIGUITY " << c << " " << a << "\n";
        return 3;
      }
      if ((observed[c][2 * a] & ~prescribed[c][a]) ||
          (observed[c][2 * a + 1] & prescribed[c][a])) {
        cerr << "RESPONSE DIFFERENCE " << c << " " << a << "\n";
        return 4;
      }
      any |= (observed[c][2 * a] | observed[c][2 * a + 1]) != 0;
    }
    nonzero += any;
  }
  cout << "PASS independent cellwise update and forward/backward audit: states=" << n
       << " macros=" << k << " ranks=" << nc << " edges=" << edges
       << " rank_preserving_edges=" << same
       << " source_macro_pairs_with_internal_paths=" << paths_with_same
       << " nonzero_ranks=" << nonzero << "\n";
}
