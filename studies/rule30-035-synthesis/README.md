# RULE30-035 · Testing the proposed contradiction

The full target is that for every P>0 and every transient T the centered singleton has some t≥T with c(t+P)≠c(t). The two proof attempts below use different parts of this quantifier. One tries to force propagation across infinitely many ages. The other tries to remove an arbitrary transient. Both encounter genuine nonlinear Rule 30 counterexamples to their proposed intermediate implications. The official prize theorem remains open.

## Can the local resets be joined?

Under a periodic center that changes under a five-tick shift, the previous study forced resets to return in a fixed strip about the center. A possible proof would use resets near spatial discrepancies to build a path backwards to the western edge. One might hope that failure of such a path leaves a large reset-free rectangle, where the official five-row rigidity theorem applies. This inference fails even with much stronger local coverage.

Take the genuine spatially four-periodic Rule 30 evolution archived in RULE30-030. Its center has period eight and five-tick disagreements occur arbitrarily late. For every time T and every spatial site x, the rectangle of times T,T+1 and sites x through x+5 contains a complete 010. On even rows such markers recur at intervals of four. On odd rows every bounded positive black run has length three. Consequently no two consecutive rows contain admissible resets at any sites, even allowing all words of the form zero, 3m+1 black cells, zero. A consecutive chain has length at most one despite the absence of even a single reset-free two-by-six rectangle. [New proof](StripesGap.lean) · [Genuine period-eight evolution and rule check](../rule30-030/EpochEther.lean) · [Prior localization](../rule30-035-threshold/UniformFive.lean)

The control starts from a spatially periodic row and has a periodic mask. A hypothetical periodic center on the actual singleton would have a nonperiodic mask by the official masked version of Jen's theorem. The present counterexample rules out deducing a path from reset coverage and the exact local dynamics alone. The true singleton does supply a reset near its western edge at every age from two onward. Those particular resets can only terminate a path. The coupled two-tick result also bounds methods which recover whole western prefixes while allowing all completions. [Singleton edge markers](../rule30-035-threshold/WesternAnchor.lean) · [Two-tick limitation](../rule30-035-threshold/Coupled.lean)

## Can one pull periodicity back past its earliest onset?

Finite rows have unique finite predecessors when they lie in the finite image. This does not make the output at one stationary site reversible from all its other temporal readings. Take two fixed finite seeds, with occupied sites {0} and {0,1}. For each positive even observer x their complete traces at x differ exactly at age x−1. Equivalently, for every n≥0 use the fixed observer x=2n+2 and start reading at age n+1. The two traces then agree at every elapsed time except n. The proof specializes the previously verified stripe-seed formula. The seeds and the observer convention are explicit. These are two initial seeds, whereas the eventual-period hypothesis compares different times of one seed at x=0. [Exact single-discrepancy proof](OnsetControl.lean) · [Stripe-seed formula and attribution](../rule30-031/AncestralComb.lean)

## Which information is still missing?

From a proposed center clock and an initial eastern ray, the rule determines the entire eastern future one tick at a time. For the actual singleton the eastern ray is all white at age zero and a specific finite ray at each later age. An arbitrary externally driven input at site 2 can defeat any positive fractional mask-matching bound while respecting every update at sites x≤1. Replacing that input with the actual eastern evolution is an additional obligation. Conversely the period-36 construction supplies one split in a genuine full history after an arbitrarily long shared past. It gives no independent rule for adding a second later split: a new incoming disturbance can encounter the part of the diagram changed by the earlier one. [Half-line control](../rule30-035-threshold/ThinMatch.lean) · [Full period-36 construction](../rule30-034/EtherFork.lean)

A quantitative sufficient condition for the reset route is known. At permitted start age N≥T let C_N(n) count the distinct masked words of n whole periods starting at N+jP on the singleton. Some pair has match fraction at least nP/(N+P C_N(n)). The threshold 3b≤5k+2 is attainable via this estimate if 3(N+P C_N(n))≤5nP+2. A proof still has to force an appropriate match together with nonlinear ancestral constraints on that same pair, or force a second periodic column by another means. The controls above neither realize the hypothetical centered singleton nor show that its center is periodic. No universal contradiction has passed the official checker. [Quantitative proof](../rule30-035-threshold/MatchRate.lean) · [Official prize statement](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30Prize.lean)

## Evidence

David Boyd (Bropdrop) directed the research. OpenAI Codex developed and checked the two counterexample proofs using the cited prior results. The quantitative ancestry source is c0741eca362b944c21cc65d44d0ab7b94256a037 and the threshold study is bd02656c7dc42c3bbe8ef95a1e4d464a4e672a25. The previous studies remain unchanged. To reproduce the partial claims with a supported pinned Wolfram kit and its configured Lake dependencies, run the following from this directory.

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```

[Two official-checkout replays and transitive axiom audits](evidence/)
