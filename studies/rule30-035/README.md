# RULE30-035 · Quantitative ancestry

Assume the genuine centered singleton has period P>0 at the center from age T. The prior operation produced paired limiting histories with a first masked split. Here both observations are finite and their ages have explicit bounds. The stationary center can still conceal the split. The proofs use the nonlinear rule and the exact singleton; the separate countermodels below state where their initial data differ.

## How early is a split guaranteed?

Write m(t)=c(t) OR u(t,1). Choose any starting age N≥T and requested matching depth h≥0. In the h-tick center word at N, take the maximal white runs with lengths L₁,…,Lᵣ, and put K=∏(Lᵢ+1), with empty product one. There exist counts i<j≤K and a first disagreement offset k such that, for a=N+iP and b=N+jP,

    h ≤ k < b ≤ N+PK
    m(a+s) = m(b+s) for 0 ≤ s < k
    m(a+k) ≠ m(b+k).

Thus the later split age B=b+k is less than 2(N+PK). Without knowing the clock word it is less than 2(N+P·2ʰ). These are bounds for existence of some pair. They do not bound the first appearance of a specified pair of limiting histories. During a white run the right bit can switch from white to black at most once, since its update there is the OR of itself and the next bit. Its switch position gives at most Lᵢ+1 possibilities. At a black tick the mask is fixed. Pigeonhole on K+1 starting ages gives matching masks for h ticks; the official finite window form of Jen forces them to separate before offset b. The centers at all compared times still agree. [Proof](ForkAge.lean) · [Official reconstruction and window theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)

At the first split the two western triangles agree through spatial depth k and disagree on the next characteristic. Direct crossing of the later occupied boundary would require 2k+1>B, equivalently k≥b. Every genuine match at b≥2 actually satisfies k+2≤b. Equality in this latter bound is attained for a matching window starting at ages 0 and 3. For each n≥2, if b−a≥2^(2^(n+1)), the stronger k+6n≤b+2 holds. Deep western diagonals that settle black supply the additional excluded sites. The true Rule 150 singleton violates this Rule 30 bound at ages 0 and 256 and depth 255 while its center stays black. [Proofs and control](FiniteFront.lean)

## Pulling the comparison back through actual nonlinear resets

An output word 010 forces a black predecessor immediately west of its start, independently of the unobserved eastern continuation. Write r₀=0 for the right endpoint of the starting comparison. At reverse step j, a marker at p in the later singleton row b−j can be used when rⱼ₊₁<p and p+2≤rⱼ. A chain of q≤a such resets pulls the common row interval [−k,0] back to [−k−q,r_q]. A contradiction follows if

    b ≤ k+2q       and       q−b ≤ r_q.

The cell q−b is exactly the later row’s black western edge and strictly outside the earlier row. Either an original center observation or a masked-neighbor observation would have to disagree. This implication is unconditional for two singleton ages satisfying its hypotheses. [Same-orbit exclusion](ForkCorridor.lean)

There is a quantitative limit to this procedure. For q>0 the right endpoint loses at least 4q−1 sites. This holds even for resets of the form zero, 3m+1 black cells, zero. The final white bit of an earlier reset must lie strictly west of the black predecessor forced by the following reset. That extra site is the source of the factor four. Alternating spatial stripes are a genuine fixed Rule 30 configuration attaining the cumulative loss for every q. In particular reaching the later edge via this procedure requires **3b≤5k+2**. This inequality alone supplies no markers. The occurrence theorem bounds b from above using a generally exponential expression in h and guarantees only k≥h. For example, in an alternating candidate clock at even depth h=2n one has K=2ⁿ. The upper bound on b and the required fraction of b are different estimates. [Speed bound and sharp control](ForkCorridor.lean)

## What happens to the period-36 control?

For every singleton age T≥0 and every integer phase of the period-36 reference history, take H=4⌊T/6⌋+20. Either the centers differ at some offset s≤H or the masked right observations differ at some offset s<H. The reference pattern travels by 23 sites modulo 36 per tick. A line of accessible 010 markers lets the inverse right endpoint retreat five sites per tick while the left endpoint gains one. Every four adjacent reference sites include a black cell. These facts force a black singleton cell outside its actual support if both observations agree through this horizon.

More generally any genuine history with the same pair of observations has at least n black cells k ticks earlier when k≤T and 4n+4k+17≤H. The proof locates one in each of n disjoint four-site intervals. The singleton result applies to the reference member of the counterexample in every phase. The shared center alone does not give the joint agreement used in either conclusion. Local convergence to that reference with arbitrarily large absolute ages remains possible as far as these theorems show. [General inverse reconstruction, black-cell budget and period-36 proof](EtherAge.lean) · [Preserved complete cancellation histories](../rule30-034/EtherFork.lean)

## Independent information tests

* For a finite ancestor with occupied endpoints exactly −r and r, r>0, consider its row after k ticks. For each interior ancestor coordinate choose any observation on its fastest right-moving ray at or after tick k. The 2r−1 readings give a bijection between the family of distinct present rows and binary words. Omitting j readings leaves exactly 2ʲ compatible rows for every retained word. At k≥r all the readings can be made simultaneously strictly east of the center. Rightmost-difference propagation proves injectivity and exact finite counting gives surjectivity. This quantifies how much of a deep finite ancestry can reside away from the stationary observer. [Exact information theorem](Info.lean)
* Given any finite horizon H, any prescribed word of H+1 center bits and any number m of remote marker bits, genuine finite evolutions realize that word with a common child row on [−H,H] and the same occupied endpoints. The previous center bit is exactly the OR of the m independently selectable markers. Its white-value indicator requires polynomial degree m on this family. This concerns true finite predecessors and arbitrary finite words; the constructed seeds depend on the horizon. [Inverse construction](Alt.lean)

The remaining obligation on the reset route is to force a joint match of sufficiently large relative depth and a chain of actual resets covering the later edge, under arbitrary proposed P and T. The period-36 calculation supplies that chain for a specified reference. It does not supply it for the two histories selected by a hypothetical periodic singleton center.

## Reproduction and provenance

RULE30-034 was reproduced from source dcdffe37810c213ec8b1b141344eb005b8b50697 and preservation commit 941c476493d4ed9b74683e7a48f2513fa198c240. Both earlier verification transcripts reproduced byte for byte. David Boyd (Bropdrop) directed the research. OpenAI Codex developed the proofs and performed the checks. The work uses the official Jen and masked-window theorems, the official western diagonal results and the earlier reset language attributed in RULE30-032. No historical priority claim is made.

From this directory run the following with a pinned Wolfram kit and its configured Lake dependencies.

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```

Two separate official checkouts on the same host accepted the partial claims in Lean 4.35.0. Both standalone kernel replays and full transitive audits passed. The official prize target remains open. [Qualification](evidence/qualification.log) · [Baseline reproduction](evidence/baseline.log)
