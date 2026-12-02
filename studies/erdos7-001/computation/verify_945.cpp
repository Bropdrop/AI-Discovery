// Independently implemented integer-only replay: residue histograms, not
// Python bitsets, with a different branching order.  No numerical optimizer.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;
constexpr int L = 945;
std::vector<int> universe;
std::vector<int> mods{9,21,15,27,35,63,45,105,189,135,315,945};
std::vector<std::vector<int>> residues;
std::vector<std::vector<std::vector<int>>> members;
std::array<int,432> multiplicity{};
std::array<long long,13> nodes{}, prunes{};
std::vector<std::pair<int,int>> path, counterexample;
Clock::time_point begun;
int target = 754;
bool timed_out = false;

bool visit(int depth, int covered) {
    nodes[depth]++;
    long long total = std::accumulate(nodes.begin(),nodes.end(),0LL);
    if (total % 1024 == 0 &&
        std::chrono::duration<double>(Clock::now()-begun).count() > 45.0) {
        timed_out=true;
        return false;
    }
    int bound=covered;
    for (int j=depth;j<(int)mods.size();j++) {
        int best=0;
        for (const auto &cell:members[j]) {
            int count=0;
            for (int i:cell) count += multiplicity[i]==0;
            best=std::max(best,count);
        }
        bound+=best;
    }
    if (bound <= target-513) {
        prunes[depth]++;
        return true;
    }
    if (depth==(int)mods.size()) {
        counterexample=path;
        return false;
    }
    // Ascending residues intentionally differ from the Python greedy ordering.
    for (int a=0;a<(int)residues[depth].size();a++) {
        int newly=0;
        for (int i:members[depth][a]) newly += multiplicity[i]++ == 0;
        path.emplace_back(mods[depth],residues[depth][a]);
        bool done=visit(depth+1,covered+newly);
        path.pop_back();
        for (int i:members[depth][a]) multiplicity[i]--;
        if (!done) return false;
    }
    return true;
}

int main(int argc,char **argv) {
    if (argc>1) target=std::atoi(argv[1]);
    begun=Clock::now();
    for (int n=0;n<L;n++) if (std::gcd(n,105)==1) universe.push_back(n);
    assert(universe.size()==432);
    for (int d:mods) {
        int rad=1;
        for (int p:{3,5,7}) if (d%p==0) rad*=p;
        std::vector<int> rr;
        std::vector<std::vector<int>> mm;
        for (int a=0;a<d;a++) {
            if (std::gcd(a,rad)!=1 || (d==9 && a!=1)) continue;
            rr.push_back(a);
            std::vector<int> cell;
            for (int i=0;i<432;i++) if (universe[i]%d==a) cell.push_back(i);
            mm.push_back(cell);
        }
        residues.push_back(rr); members.push_back(mm);
    }
    // Separate exact witness check over all 945 residues.
    std::vector<std::pair<int,int>> witness{{3,0},{5,0},{7,0},{9,1},{15,2},
        {21,2},{27,4},{35,1},{45,7},{63,5},{105,8},{135,13},{189,76},
        {315,11},{945,16}};
    int witness_coverage=0;
    for (int n=0;n<L;n++) {
        bool hit=false;
        for (auto [d,a]:witness) if (n%d==a) hit=true;
        witness_coverage+=hit;
    }
    assert(witness_coverage==754);
    bool certified=visit(0,0);
    std::cout << "{\n  \"period\": 945,\n  \"target\": " << target
              << ",\n  \"certified\": " << (certified?"true":"false")
              << ",\n  \"timed_out\": " << (timed_out?"true":"false")
              << ",\n  \"verified_witness_coverage\": " << witness_coverage
              << ",\n  \"visited_nodes\": "
              << std::accumulate(nodes.begin(),nodes.end(),0LL)
              << ",\n  \"elapsed_seconds\": "
              << std::chrono::duration<double>(Clock::now()-begun).count()
              << ",\n  \"counterexample_to_target\": [";
    for (int i=0;i<(int)counterexample.size();i++) {
        if (i) std::cout<<",";
        std::cout<<"["<<counterexample[i].first<<","<<counterexample[i].second<<"]";
    }
    std::cout<<"]\n}\n";
    return timed_out?2:0;
}
