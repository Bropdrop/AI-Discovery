#!/usr/bin/env python3
"""Reproduce the width-14 mixed-clock certificate and its Lean kernel checks.

No external service, random choice, or inference API is used. A local C++17
search computes all endpoint-correlated macro paths, SCCs and a compatible
rank. Python recomputes every forward/drop envelope from the resulting rank,
asserts all response checks, and emits ordinary Lean proofs. Only Lean's
kernel-checked source theorem is a formal qualification.

Usage: python generate_mixed_clock.py --check
       python generate_mixed_clock.py --output MixedClock.lean
Requires Python 3.10+, a C++17 compiler, and (for formal replay) Lean 4.35.0.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import tempfile

CPP_SEARCH = '#include <algorithm>\n#include <cstdint>\n#include <functional>\n#include <fstream>\n#include <iostream>\n#include <string>\n#include <vector>\n\nstruct Edge { int dst, label; uint64_t one, zero; };\nint main(int argc,char**argv){\n int width=std::stoi(argv[1]),n=1<<width,mask=n-1;\n std::vector<std::string> words;\n for(int i=2;i<argc;++i)words.push_back(argv[i]);\n for(auto w:words)if(w.size()>63)return 2;\n std::vector<std::vector<Edge>> graph(n);\n std::vector<int> active,next,seen(n,0);\n std::vector<uint64_t> ones(n),zeros(n),nextOne(n),nextZero(n);\n int stamp=0;uint64_t edges=0;\n for(int source=0;source<n;++source){\n  for(int a=0;a<(int)words.size();++a){\n   active={source};ones[source]=zeros[source]=0;\n   for(int t=0;t<(int)words[a].size();++t){\n    ++stamp;next.clear();int c=words[a][t]-\'0\';\n    for(int x:active){\n     auto one=ones[x],zero=zeros[x];\n     if(!c){if(x&1)one|=uint64_t(1)<<t;else zero|=uint64_t(1)<<t;}\n     for(int ext=0;ext<2;++ext){\n      int y=(((x<<1)|c)^(x|(x>>1)|(ext<<(width-1))))&mask;\n      if(seen[y]!=stamp){seen[y]=stamp;next.push_back(y);nextOne[y]=one;nextZero[y]=zero;}\n      else{nextOne[y]|=one;nextZero[y]|=zero;}\n     }\n    }\n    active.swap(next);ones.swap(nextOne);zeros.swap(nextZero);\n   }\n   for(int y:active)graph[source].push_back({y,a,ones[y],zeros[y]});\n  }\n  edges+=graph[source].size();\n }\n std::cerr<<"width="<<width<<" nodes="<<n<<" edges="<<edges<<"\\n";\n std::vector<int> num(n,-1),low(n),stack,comp(n,-1),sizes;std::vector<bool> on(n,false);int count=0;\n std::function<void(int)> dfs=[&](int x){\n  num[x]=low[x]=count++;stack.push_back(x);on[x]=true;\n  for(auto e:graph[x]){int y=e.dst;if(num[y]<0){dfs(y);low[x]=std::min(low[x],low[y]);}else if(on[y])low[x]=std::min(low[x],num[y]);}\n  if(low[x]==num[x]){int size=0;while(true){int y=stack.back();stack.pop_back();on[y]=false;comp[y]=sizes.size();++size;if(x==y)break;}sizes.push_back(size);}\n };\n for(int i=0;i<n;++i)if(num[i]<0)dfs(i);\n std::vector<std::vector<uint64_t>> one(sizes.size(),std::vector<uint64_t>(words.size())),zero=one;\n std::vector<uint64_t> inside(sizes.size());\n for(int s=0;s<n;++s)for(auto e:graph[s])if(comp[s]==comp[e.dst]){one[comp[s]][e.label]|=e.one;zero[comp[s]][e.label]|=e.zero;++inside[comp[s]];}\n int bad=0,cyclic=0;\n for(int c=0;c<(int)sizes.size();++c)if(inside[c]){\n  ++cyclic;bool wrong=false;for(int a=0;a<(int)words.size();++a)if(one[c][a]&zero[c][a])wrong=true;\n  bad+=wrong;std::cout<<"component "<<c<<" size "<<sizes[c]<<" edges "<<inside[c]<<" consistent "<<!wrong<<" outputs";\n  for(int a=0;a<(int)words.size();++a)std::cout<<" ("<<one[c][a]<<","<<zero[c][a]<<")";\n  std::cout<<"\\n";\n }\n std::cout<<"components="<<sizes.size()<<" cyclic="<<cyclic<<" bad="<<bad<<"\\n";\n\n std::vector<int> rank(sizes.size(),-1);\n std::vector<std::vector<uint64_t>> ro,rz;\n for(int c=0;c<(int)sizes.size();++c){\n  int r=0;\n  for(int s=0;s<n;++s)if(comp[s]==c)for(auto e:graph[s])if(comp[e.dst]!=c){\n   if(comp[e.dst]>c){std::cerr<<"WRONG ORDER";return 6;}\n   r=std::max(r,rank[comp[e.dst]]+1);\n  }\n  if(inside[c])while(r<(int)ro.size()){\n   bool good=true;\n   for(int a=0;a<(int)words.size();++a)\n    if((one[c][a]&rz[r][a])||(zero[c][a]&ro[r][a]))good=false;\n   if(good)break;\n   ++r;\n  }\n  while(r>=(int)ro.size()){ro.push_back(std::vector<uint64_t>(words.size()));rz.push_back(std::vector<uint64_t>(words.size()));}\n  if(inside[c])for(int a=0;a<(int)words.size();++a){ro[r][a]|=one[c][a];rz[r][a]|=zero[c][a];}\n  rank[c]=r;\n }\n std::vector<int> rc(ro.size());\n for(int s=0;s<n;++s)++rc[rank[comp[s]]];\n std::cout<<"compressedRanks="<<ro.size()<<" counts:";for(int x:rc)std::cout<<" "<<x;std::cout<<"\\n";\n std::vector<bool> warm(n,true);\n for(int k=0;k<5;++k){\n  std::vector<bool> target(n,false);\n  for(int s=0;s<n;++s)if(warm[s])for(auto e:graph[s])target[e.dst]=true;\n  warm=target;\n  std::cout<<"warm "<<k+1<<" size "<<std::count(warm.begin(),warm.end(),true)<<" ranks:";\n  std::vector<int> wc(ro.size());for(int s=0;s<n;++s)if(warm[s])++wc[rank[comp[s]]];for(int x:wc)std::cout<<" "<<x;std::cout<<"\\n";\n }\n if(!bad){\n  std::ofstream out("grammar_compact_certificate.txt");\n  out<<width<<" "<<words.size()<<" "<<ro.size()<<"\\n";\n  for(auto w:words)out<<w<<"\\n";\n  for(int s=0;s<n;++s)out<<rank[comp[s]]<<" ";out<<"\\n";\n  for(int r=0;r<(int)ro.size();++r){for(int a=0;a<(int)words.size();++a)out<<ro[r][a]<<" "<<rz[r][a]<<" ";out<<"\\n";}\n }\n if(!bad){\n  std::ofstream out("grammar_words_certificate.txt");\n  out<<width<<" "<<words.size()<<" "<<sizes.size()<<"\\n";\n  for(auto w:words)out<<w<<"\\n";\n  for(int x:comp)out<<x<<" ";out<<"\\n";\n  for(int c=0;c<(int)sizes.size();++c){for(int a=0;a<(int)words.size();++a)out<<one[c][a]<<" "<<zero[c][a]<<" ";out<<"\\n";}\n }\n}\n'

PROOF_PREFIX = 'import Ruliology.CellularAutomata.Rule30RankedWords\n\n/-! A finite path certificate for ranked masked response laws.\n\n`F i` is a forward envelope. `D i` is a forward-closed envelope whose\nterminal states have strictly smaller rank. Hence a path preserving its\ninitial rank cannot visit any `D i`, and its response is fixed wherever\nthe certificate fixes the response on `F i` outside `D i`.\n-/\n\n\nnamespace Rule30MixedPathCert\n\nopen Ruliology.CellularAutomata\nopen Rule30Jen Rule30MaskedJen Rule30StripCertificates\nopen Rule30RunEnvelopes Rule30RankedWords\n\ntheorem code_step_mem {K t : Nat} {w : List Bool} (hw : Reads t w)\n    (F : Nat → Nat)\n    (hstep : ∀ i, i < w.length →\n      Sub (image K (w.getD i false) (F i)) (F (i + 1)))\n    {i : Nat} (hi : i < w.length)\n    (hmem : (F i).testBit (code K (t + i)) = true) :\n    (F (i + 1)).testBit (code K (t + (i + 1))) = true := by\n  have hread : Reads (t + i) [w.getD i false] := by\n    intro j hj\n    have hj0 : j = 0 := by simpa using hj\n    subst j\n    simpa using hw i hi\n  have hnext := code_word hread hmem\n  apply hstep i hi\n  simpa [applyWord, Nat.add_assoc] using hnext\n\ntheorem code_path_mem {K t : Nat} {w : List Bool} (hw : Reads t w)\n    (F : Nat → Nat)\n    (hstep : ∀ i, i < w.length →\n      Sub (image K (w.getD i false) (F i)) (F (i + 1)))\n    {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length)\n    (hmem : (F a).testBit (code K (t + a)) = true) :\n    (F b).testBit (code K (t + b)) = true := by\n  have hforward : ∀ d, a + d ≤ w.length →\n      (F (a + d)).testBit (code K (t + (a + d))) = true := by\n    intro d\n    induction d with\n    | zero => intro _; simpa using hmem\n    | succ d ih =>\n      intro hd\n      have hm := ih (by omega)\n      have hn := code_step_mem hw F hstep (i := a + d) (by omega) hm\n      simpa [Nat.add_assoc] using hn\n  have heq : a + (b - a) = b := by omega\n  simpa [heq] using hforward (b - a) (by omega)\n\n/-- Endpoint rank cannot increase; equality fixes the entire masked word.\nThe drop envelope can be larger than the genuinely reachable drop states. -/\ntheorem path_response {K t r : Nat} {w : List Bool}\n    (hK : 0 < K) (rank : Nat → Nat) (g : Nat → Bool)\n    (F D : Nat → Nat) (hw : Reads t w)\n    (hF : ∀ i, i < w.length →\n      Sub (image K (w.getD i false) (F i)) (F (i + 1)))\n    (hD : ∀ i, i < w.length →\n      Sub (image K (w.getD i false) (D i)) (D (i + 1)))\n    (hfinalF : ∀ s, s < 2 ^ K → (F w.length).testBit s = true → rank s ≤ r)\n    (hfinalD : ∀ s, s < 2 ^ K → (D w.length).testBit s = true → rank s < r)\n    (hobs : ∀ i, i < w.length → ∀ s, s < 2 ^ K →\n      (F i).testBit s = true → (D i).testBit s = false →\n      (w.getD i false || s.testBit 0) = g i)\n    (hstart : (F 0).testBit (code K t) = true) :\n    rank (code K (t + w.length)) ≤ r ∧\n      (rank (code K (t + w.length)) = r →\n        ∀ i, i < w.length → orCol 0 (t + i) = g i) := by\n  have hmem : ∀ i, i ≤ w.length → (F i).testBit (code K (t + i)) = true := by\n    intro i hi\n    exact code_path_mem hw F hF (a := 0) (by omega) hi (by simpa using hstart)\n  have hend : rank (code K (t + w.length)) ≤ r :=\n    hfinalF _ (enc_encRow K (t + w.length) 0).1 (hmem _ (by omega))\n  refine ⟨hend, fun heq i hi => ?_⟩\n  have hnotD : (D i).testBit (code K (t + i)) = false := by\n    cases hd : (D i).testBit (code K (t + i))\n    · rfl\n    · have hlast := code_path_mem hw D hD (a := i) (b := w.length)\n        (by omega) (by omega) hd\n      have hlt := hfinalD _ (enc_encRow K (t + w.length) 0).1 hlast\n      change rank (code K (t + w.length)) < r at hlt\n      omega\n  have hout := hobs i hi _ (enc_encRow K (t + i) 0).1 (hmem i (by omega)) hnotD\n  have hbit : (code K (t + i)).testBit 0 = cell (t + i) 1 := by\n    simpa using (enc_encRow K (t + i) 0).2 0 hK\n  simpa [orCol, hw i hi, hbit] using hout\n\n/-- Executable `covers` checks supply the semantic path steps above. -/\ntheorem path_response_of_covers {K t r : Nat} {w : List Bool}\n    (hK : 0 < K) (rank : Nat → Nat) (g : Nat → Bool)\n    (F D : Nat → Nat) (hw : Reads t w)\n    (hF : ∀ i, i < w.length →\n      covers K (w.getD i false) (F i) (F (i + 1)) = true)\n    (hD : ∀ i, i < w.length →\n      covers K (w.getD i false) (D i) (D (i + 1)) = true)\n    (hfinalF : ∀ s, s < 2 ^ K → (F w.length).testBit s = true → rank s ≤ r)\n    (hfinalD : ∀ s, s < 2 ^ K → (D w.length).testBit s = true → rank s < r)\n    (hobs : ∀ i, i < w.length → ∀ s, s < 2 ^ K →\n      (F i).testBit s = true → (D i).testBit s = false →\n      (w.getD i false || s.testBit 0) = g i)\n    (hstart : (F 0).testBit (code K t) = true) :\n    rank (code K (t + w.length)) ≤ r ∧\n      (rank (code K (t + w.length)) = r →\n        ∀ i, i < w.length → orCol 0 (t + i) = g i) :=\n  path_response hK rank g F D hw\n    (fun i hi => covers_sound (hF i hi))\n    (fun i hi => covers_sound (hD i hi)) hfinalF hfinalD hobs hstart\n\nend Rule30MixedPathCert\n\n/-!\n# A mixed family of excluded eventual center words\n\nLet A = 1 followed by ten zeroes, and B = three ones followed by seventeen\nzeroes. A finite path certificate certifies all three macros AA, AB, and B\nwith one shared rank. The certified rank is defined on every fourteen-cell\nstrip, including every possible strip at an arbitrary restart time.\n\nThe finite checks below use ordinary kernel reduction. They do not solve\nProblem 1 and make no claim about center words outside this macro family.\n-/\n\nnamespace Rule30MixedCheckAdapter\n\nopen Ruliology.CellularAutomata\nopen Rule30Jen Rule30MaskedJen Rule30StripCertificates\nopen Rule30RunEnvelopes Rule30RankedWords Rule30MixedPathCert\n\n/-- Check both forward envelopes and the response outside the drop envelope.\nThe XOR mask also checks `D \\ F`, harmlessly strengthening the certificate. -/\ndef phaseCheck (K : Nat) (w : List Bool) (g : Nat → Bool)\n    (F D : Nat → Nat) (i : Nat) : Bool :=\n  covers K (w.getD i false) (F i) (F (i + 1)) &&\n  covers K (w.getD i false) (D i) (D (i + 1)) &&\n  checkMask (fun s => (w.getD i false || s.testBit 0) == g i)\n    K 0 (F i ^^^ D i)\n\n/-- A complete finite check: phase transport, endpoint rank bound, strict drop. -/\ndef pathCheck (K : Nat) (w : List Bool) (rank : Nat → Nat) (r : Nat)\n    (g : Nat → Bool) (F D : Nat → Nat) : Bool :=\n  allBelow (phaseCheck K w g F D) w.length &&\n  checkMask (fun s => decide (rank s ≤ r)) K 0 (F w.length) &&\n  checkMask (fun s => decide (rank s < r)) K 0 (D w.length)\n\ntheorem path_response_of_check {K t r : Nat} {w : List Bool}\n    (hK : 0 < K) (rank : Nat → Nat) (g : Nat → Bool)\n    (F D : Nat → Nat) (hw : Reads t w)\n    (hcheck : pathCheck K w rank r g F D = true)\n    (hstart : (F 0).testBit (code K t) = true) :\n    rank (code K (t + w.length)) ≤ r ∧\n      (rank (code K (t + w.length)) = r →\n        ∀ i, i < w.length → orCol 0 (t + i) = g i) := by\n  simp only [pathCheck, Bool.and_eq_true] at hcheck\n  have hphase (i : Nat) (hi : i < w.length) := allBelow_spec hcheck.1.1 i hi\n  have hparts (i : Nat) (hi : i < w.length) :\n      (covers K (w.getD i false) (F i) (F (i + 1)) = true ∧\n       covers K (w.getD i false) (D i) (D (i + 1)) = true) ∧\n      checkMask (fun s => (w.getD i false || s.testBit 0) == g i)\n        K 0 (F i ^^^ D i) = true := by\n    simpa only [phaseCheck, Bool.and_eq_true] using hphase i hi\n  apply path_response_of_covers hK rank g F D hw\n    (fun i hi => (hparts i hi).1.1)\n    (fun i hi => (hparts i hi).1.2)\n  · intro s hs hm\n    have hh := checkMask_spec _ K 0 _ hcheck.1.2 s hs hm\n    simpa only [Nat.zero_add, decide_eq_true_eq] using hh\n  · intro s hs hm\n    have hh := checkMask_spec _ K 0 _ hcheck.2 s hs hm\n    simpa only [Nat.zero_add, decide_eq_true_eq] using hh\n  · intro i hi s hs hf hd\n    have hm : (F i ^^^ D i).testBit s = true := by\n      simp only [Nat.testBit_xor, hf, hd]\n      rfl\n    have hh := checkMask_spec _ K 0 _ (hparts i hi).2 s hs hm\n    simpa only [Nat.zero_add, beq_iff_eq] using hh\n  · exact hstart\n\nend Rule30MixedCheckAdapter\n\nnamespace Rule30Submission.MixedClock\n\nopen Ruliology.CellularAutomata\nopen Rule30Jen Rule30MaskedJen Rule30StripCertificates\nopen Rule30RunEnvelopes Rule30RankedWords Rule30MixedPathCert\n\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\ndef A : List Bool := true :: List.replicate 10 false\ndef B : List Bool := List.replicate 3 true ++ List.replicate 17 false\n\ndef macroWord : Nat → List Bool\n  | 0 => A ++ A\n  | 1 => A ++ B\n  | 2 => B\n  | _ => []\n\n'

PROOF_SUFFIX = '\n/-- The finite initial check supplies the actual initial rank and its envelope. -/\ntheorem initial_membership (t : Nat) :\n    rank (code 14 t) < 14 ∧\n      (initial (rank (code 14 t))).testBit (code 14 t) = true := by\n  have hbound := (enc_encRow 14 t 0).1\n  have hfull : (fullSet 14).testBit (code 14 t) = true := by\n    simp only [fullSet, Nat.testBit_two_pow_sub_one]\n    exact decide_eq_true hbound\n  have h := checkMask_spec _ 14 0 _ initial_checked _ hbound hfull\n  simpa only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] using h\n\n/-- Every macro preserves the full state universe and decreases the shared rank.\nWhen the rank is preserved, the mask is the stated finite response word. -/\ntheorem ranked_macro (a : Nat) (ha : a < 3) :\n    Ranked 14 (fullSet 14) rank (macroWord a) (response a) := by\n  intro t hw _\n  obtain ⟨hr, hstart⟩ := initial_membership t\n  have hc := path_checked a (rank (code 14 t)) ha hr\n  simp only [pathCheck, Bool.and_eq_true] at hc\n  have heq : initial (rank (code 14 t)) = forward a (rank (code 14 t)) 0 :=\n    beq_iff_eq.mp hc.1.1.1\n  rw [heq] at hstart\n  have hcheck : Rule30MixedCheckAdapter.pathCheck 14 (macroWord a) rank\n      (rank (code 14 t)) (response a (rank (code 14 t)))\n      (forward a (rank (code 14 t))) (drop a (rank (code 14 t))) = true := by\n    change (allBelow (phaseCheck a (rank (code 14 t))) (macroWord a).length &&\n      checkMask (fun s => decide (rank s ≤ rank (code 14 t))) 14 0\n        (forward a (rank (code 14 t)) (macroWord a).length) &&\n      checkMask (fun s => decide (rank s < rank (code 14 t))) 14 0\n        (drop a (rank (code 14 t)) (macroWord a).length)) = true\n    exact Bool.and_eq_true_iff.mpr\n      ⟨Bool.and_eq_true_iff.mpr ⟨hc.1.1.2, hc.1.2⟩, hc.2⟩\n  have hresponse := Rule30MixedCheckAdapter.path_response_of_check\n    (by decide : 0 < 14) rank (response a (rank (code 14 t)))\n    (forward a (rank (code 14 t))) (drop a (rank (code 14 t))) hw hcheck hstart\n  refine ⟨?_, hresponse⟩\n  simp only [fullSet, Nat.testBit_two_pow_sub_one]\n  exact decide_eq_true (enc_encRow 14 (t + (macroWord a).length) 0).1\n\ntheorem macro_nonempty (a : Nat) (ha : a < 3) : 0 < (macroWord a).length := by\n  match a with\n  | 0 => decide\n  | 1 => decide\n  | 2 => decide\n  | a + 3 => omega\n'


def search_and_envelopes():
    with tempfile.TemporaryDirectory(prefix="rule30-mixed-search-") as directory:
        work = Path(directory)
        (work / "search.cpp").write_text(CPP_SEARCH)
        subprocess.run(["g++", "-O3", "-std=c++17", "search.cpp", "-o", "search"],
                       cwd=work, check=True, capture_output=True, text=True)
        A = "1" + "0" * 10
        B = "111" + "0" * 17
        result = subprocess.run([str(work / "search"), "14", A+A, A+B, B],
                                cwd=work, check=True, capture_output=True, text=True)
        raw = (work / "grammar_compact_certificate.txt").read_text().splitlines()
    K, na, nr = map(int, raw[0].split())
    words = raw[1:1+na]
    rank = list(map(int, raw[1+na].split()))
    one = [list(map(int, line.split()))[::2] for line in raw[2+na:]]
    n = 1 << K
    assert K == 14 and na == 3 and len(rank) == n
    step = [[[
        (((s << 1) | c) ^ (s | (s >> 1) | (e << (K-1)))) & (n-1)
        for e in (0, 1)] for s in range(n)] for c in (0, 1)]
    def image(S, c):
        return {y for s in S for y in step[c][s]}
    warm = set()
    for w in words:
        S = set(range(n))
        for c in w:
            S = image(S, int(c))
        warm |= S
    # All states outside the one-macro image have a fresh top rank: they
    # necessarily drop at the endpoint, irrespective of their intermediate outputs.
    nr = max(rank[s] for s in warm) + 2
    rank = [rank[s] if s in warm else nr-1 for s in range(n)]
    assert nr == 14
    records = []
    for a, w in enumerate(words):
        for r in range(nr):
            F = [{s for s in range(n) if rank[s] == r}]
            for c in w:
                F.append(image(F[-1], int(c)))
            assert all(rank[s] <= r for s in F[-1])
            drop = [set() for _ in F]
            drop[-1] = {s for s in F[-1] if rank[s] < r}
            for i in range(len(w)-1, -1, -1):
                # Universal continuation, not merely existence of a dropping path.
                drop[i] = {s for s in F[i]
                           if all(y in drop[i+1] for y in step[int(w[i])][s])}
            for i, c in enumerate(w):
                observed = {int(c) | (s & 1) for s in F[i] - drop[i]}
                expected = 1 if c == "1" else (one[r][a] >> i) & 1
                assert observed <= {expected}, (a, r, i, observed, expected)
                assert image(F[i], int(c)) <= F[i+1]
                assert image(drop[i], int(c)) <= drop[i+1]
            records.append((a, r, F, drop))
    return dict(K=K, words=words, rank=rank, one=one, nr=nr, records=records,
                search_stdout=result.stdout, search_stderr=result.stderr,
                warm_cardinality=len(warm))

def generate(D):
    prefix = PROOF_PREFIX
    join='\n/-- Joining two small checks is a logical inference, with no external evaluation. -/\ntheorem checkMask_join (f : Nat → Bool) (h off A : Nat)\n    (lo : checkMask f h off (A % 2^(2^h)) = true)\n    (hi : checkMask f h (off+2^h) (A >>> (2^h)) = true) :\n    checkMask f (h+1) off A = true := by\n  simp only [checkMask]\n  split\n  · rfl\n  · exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩\n\n'
    # The fixed mathematical data, then masks are assigned IDs on first use.
    rank=D['rank'];nr=D['nr'];words=D['words']
    packed=sum(r<<(4*s) for s,r in enumerate(rank))
    rankdefs=f'def rankData : Nat := 0x{packed:x}\ndef rank (s : Nat) : Nat := (rankData >>> (4*s)) % 16\n'
    rankdefs+='def ones : Nat → Nat → Nat\n'
    for a in range(3):rankdefs+=f'  | {a}, r => ([{", ".join(str(D["one"][r][a]) for r in range(nr))}] : List Nat).getD r 0\n'
    rankdefs+='  | _, _ => 0\ndef response (a r i : Nat) : Bool := (macroWord a).getD i false || (ones a r).testBit i\n'
    masks={}
    def M(m):
     if m not in masks:masks[m]=f'm{len(masks)}'
     return masks[m]
    def bits(S):return sum(1<<s for s in S)
    initial=[M(bits({s for s in range(1<<D['K']) if rank[s]==r})) for r in range(nr)]
    records=[]
    for a,r,F,Drop in D['records']:
     records.append((a,r,list(map(bits,F)),list(map(bits,Drop))))
     for S in F+Drop:M(bits(S))
    lookup='def initial (r : Nat) : Nat := (['+', '.join(initial)+'] : List Nat).getD r 0\n'
    for field,idx in [('forward',2),('drop',3)]:
     lookup+=f'def {field} : Nat → Nat → Nat → Nat\n'
     for rec in records:
      a,r=rec[:2];names=[M(m) for m in rec[idx]]
      lookup+=f'  | {a}, {r}, i => ([{", ".join(names)}] : List Nat).getD i 0\n'
     lookup+='  | _, _, _ => 0\n'
    checks='\ndef phaseCheck (a r i : Nat) : Bool :=\n  covers 14 ((macroWord a).getD i false) (forward a r i) (forward a r (i+1)) &&\n  covers 14 ((macroWord a).getD i false) (drop a r i) (drop a r (i+1)) &&\n  checkMask (fun s => ((macroWord a).getD i false || s.testBit 0) == response a r i)\n    14 0 (forward a r i ^^^ drop a r i)\n\ndef pathCheck (a r : Nat) : Bool :=\n  (initial r == forward a r 0) &&\n  allBelow (phaseCheck a r) (macroWord a).length &&\n  checkMask (fun s => decide (rank s ≤ r)) 14 0 (forward a r (macroWord a).length) &&\n  checkMask (fun s => decide (rank s < r)) 14 0 (drop a r (macroWord a).length)\n\ndef initialCheck : Bool :=\n  checkMask (fun s => decide (rank s < 14) && (initial (rank s)).testBit s)\n    14 0 (fullSet 14)\n\n'
    leaves={};roots={};leafdecl=[];rootdecl=[]
    def tree(pred,h,off,A):
     if A==0:return 'rfl'
     if A.bit_count()<=256:
      key=(pred,h,off,A)
      if key not in leaves:
       name=f'leaf{len(leaves)}';leaves[key]=name
       leafdecl.append(f'theorem {name} : checkMask ({pred}) {h} {off} {M(A)} = true := by decide +kernel\n')
      return leaves[key]
     assert h>0
     half=1<<(h-1)
     lo=A&((1<<half)-1);hi=A>>half
     pl=tree(pred,h-1,off,lo);ph=tree(pred,h-1,off+half,hi)
     return f'(checkMask_join ({pred}) {h-1} {off} {M(A)} {pl} {ph})'
    def atomic(pred,A):
     key=(pred,A)
     if key not in roots:
      name=f'atomic{len(roots)}';roots[key]=name
      proof=tree(pred,14,0,A)
      rootdecl.append(f'theorem {name} : checkMask ({pred}) 14 0 {M(A)} = true := {proof}\n')
     return roots[key]
    full=(1<<(1<<14))-1
    initproof=atomic('fun s => decide (rank s < 14) && (initial (rank s)).testBit s',full)
    assemblies=[]
    def andproof(a,b):return f'(Bool.and_eq_true_iff.mpr ⟨{a}, {b}⟩)'
    for a,r,F,Drop in records:
     phases='rfl'
     for i,c in enumerate(words[a]):
      cb='true' if c=='1' else 'false'
      preds=[]
      for seq in (F,Drop):
       target=M(seq[i+1]);pred=f'fun s => {target}.testBit (stripStep 14 {cb} false s) && {target}.testBit (stripStep 14 {cb} true s)'
       preds.append(atomic(pred,seq[i]))
      expected=(c=='1') or bool((D['one'][r][a]>>i)&1)
      b='true' if expected else 'false'
      obs=atomic(f'fun s => ({cb} || s.testBit 0) == {b}',F[i]^Drop[i])
      phase=andproof(andproof(*preds),obs)
      phases=andproof(phases,phase)
     terminalF=atomic(f'fun s => decide (rank s ≤ {r})',F[-1])
     terminalD=atomic(f'fun s => decide (rank s < {r})',Drop[-1])
     proof=andproof(andproof(andproof('rfl',phases),terminalF),terminalD)
     assemblies.append(f'theorem path_checked_{a}_{r} : pathCheck {a} {r} = true := {proof}\n')
    # Build all data after mask splitting has discovered its additional small masks.
    data=rankdefs+''.join(f'def {name} : Nat := 0x{m:x}\n' for m,name in masks.items())+lookup
    source=prefix+join+'-- BEGIN GENERATED FINITE DATA\n'+data+'-- END GENERATED FINITE DATA\n'+checks
    source+='-- BEGIN GENERATED KERNEL CHECKS\n'+''.join(leafdecl)+''.join(rootdecl)
    source+=f'theorem initial_checked : initialCheck = true := {initproof}\n'+''.join(assemblies)
    source+='\ntheorem path_checked : ∀ a r, a < 3 → r < 14 → pathCheck a r = true\n'
    for a in range(3):
     for r in range(nr):source+=f'  | {a}, {r}, _, _ => path_checked_{a}_{r}\n'
     source+=f'  | {a}, r+14, _, h => by omega\n'
    source+='  | a+3, _, h, _ => by omega\n'
    source+='-- END GENERATED KERNEL CHECKS\n'+PROOF_SUFFIX+'\nend Rule30Submission.MixedClock\n'
    return source, dict(mask_constants=len(masks), leaf_checks=len(leaves),
                        atomic_checks=len(roots), max_leaf_occupied_states=256,
                        source_bytes=len(source.encode()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("MixedClock.lean"))
    parser.add_argument("--check", action="store_true",
                        help="Regenerate and require exact byte identity with --output")
    args = parser.parse_args()
    D = search_and_envelopes()
    source, report = generate(D)
    encoded = source.encode()
    if args.check:
        if args.output.read_bytes() != encoded:
            raise SystemExit("Generated source differs from the supplied Lean file")
    else:
        args.output.write_bytes(encoded)
    report.update(source_sha256=hashlib.sha256(encoded).hexdigest(),
                  byte_identity_checked=args.check, width=D["K"],
                  all_initial_states=1 << D["K"], macros=D["words"],
                  ranks=D["nr"], first_image_states=D["warm_cardinality"],
                  search_stdout=D["search_stdout"], search_stderr=D["search_stderr"])
    print(json.dumps(report, indent=2))

if __name__ == "__main__":
    main()
