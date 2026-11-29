# RULE30-032 · Ancestral separation

**Status.** Partial results for the centered singleton. The universal recurrent-pair exclusion and Wolfram Prize Problem 1 remain open.

The starting commit is `e04c86adb97ba86b2468384df92a2727e9f96058` on the unmerged research line. It proves that a center with period P > 0 from age N forces two distinct 4P-cell eastern words recurring at ages N+nP. The words share their first 2P sites, including at least one black cell. All indices below increase eastward. Eastern words start at spatial site 1.

## A finite ancestry test for either center phase

Write F for one tick of Rule 30. If y=F(x), then

    x(i−1) = y(i) XOR (x(i) OR x(i+1)).

A zero followed by 3m+1 ones and another zero in y, starting at site i, forces x(i−1)=1. To verify this, start with the two unknown parent bits on the eastern end and apply the backward map (b,c) ↦ (e XOR (b OR c),b) at each observed output e. On a run of ones, the fourth application agrees with the first on all four input pairs. The bounding zeros then force the stated black bit. Once this bit is known, its eastern neighbor drops out of the next backward step. A finite output prefix between the reset and the observer therefore determines the preceding center. This is a local Rule 30 test with no assumptions on the unseen eastern continuation. The reset language is established prior work in the official kit. We apply it to the sampled phase of a candidate recurrent pair. [Reset proof](ResetTail.lean) · [Phase test](PhaseExclusion.lean)

For example, `010` at sites 1–3 requires the preceding center to be black. At sites 1–4, `1010` requires white and `0010` requires black. A failure excludes the word even from a single occurrence after the prescribed phase. If the center is periodic from N, the preceding center is the same at every sample N+1+nP. One can apply the collision theorem at onset N+1. Under the hypothesis, a white phase exists because the official kit excludes an eventually constant black center.

**Quantitative consequence.** Partition the eastern sites 2 through 3k+1 into k disjoint triples. Fix their values. If any triple is 010, the reset determines the preceding center from the output prefix. Toggling site 1 toggles the recovered center because this site is the last XOR in the backward calculation. At most one choice for site 1 can therefore occur at that phase. There are 8^k possible suffixes and at most 7^k without that designated triple. Including all occurrences after the onset, the number of admissible words of width 3k+1 is at most

    8^k + 7^k       out of       2 · 8^k.

This holds for either preceding color. The proportion bound is (1+(7/8)^k)/2. At width m=1+3k+r, the remaining r bits give a factor of at most 2^r. This constrains occurrence in the actual singleton at the specified phase. It gives no upper bound below one on the number of recurrent extensions of a surviving prefix. [Singleton capacity theorem](PhaseCapacity.lean) · [Counting proof](Quantitative.lean)

**Candidate pairs.** Let S=2^(2P). The formal candidate set has S(S−1)^2 ordered pairs. Choose a nonwhite common prefix, then two unequal ordered suffixes. At a white predecessor phase and P≥2, the prefix `010` alone excludes exactly 2^(2P−3)·S·(S−1) members via that test. For each fixed P and fixed phase data, downward closure and finiteness make the maximum of individual exclusion depths a valid common bound once every member has an exclusion. Finiteness alone cannot remove dependence on an unbounded onset from a depth bound. [Pairs and cutoffs](PairTree.lean) · [Candidate count](PairCount.lean) · [Excluded family](ForbiddenCount.lean)

## What an infinite tree actually supplies

For the path of actual singleton rows at one phase, the earlier predicate `LiftedFork.Together` is exactly cofinal occurrence of the two coarse words. For any larger width, a cofinally occurring coarse word has a cofinally occurring extension, since the finer alphabet is finite. Two such extensions lie in one strongly connected component of any graph containing the actual path. In the reverse direction it suffices to take the original width. Increasing the width can prune a relaxed finite graph, as the twelve-tick control demonstrates. Two words already proved cofinal on the actual path automatically pass this graph test at every width. [Equivalence](PairTree.lean)

Compactness gives a coherent version of the finitely branching tree argument. For each word choose strictly increasing phase ages realizing it. On every finite set of integer time and space offsets, take a diagonal subsequence on which the cells stabilize. Each of the two resulting complete spacetime histories obeys Rule 30, and each finite patch recurs at arbitrarily late ages of the original singleton. The histories share the entire two-sided periodic center and realize the prescribed distinct eastern words at relative time zero. The two subsequences can have different ages and return gaps. [Spacetime limits](LimitPair.lean)

**Infinite ancestral disagreement.** For every such fixed co-recurrent pair there are limiting histories U,V and an H such that

    for every h ≥ H and every A, some eastern site j ≥ A differs at relative time −h.

In particular at each such past time at least one eastern ray has infinitely many black cells. To prove this, track a finite nonempty set of eastern disagreements. Its rightmost disagreement moves exactly one site east every tick by left-permutivity. An empty discrepancy set stays empty under a shared center. If the current set is unbounded, every previous set was unbounded. If its rightmost differing site is r (positive sites numbered starting at 1), a nonempty finite set h≥r ticks earlier would have propagated beyond r. An empty set could never reach the observed fork. This proves the stated quantifiers. [Formal ancestry theorem](PastDiscrepancy.lean)

There are two possibilities. The histories differ arbitrarily far east at every integer time, or there is a first one-tick transition from unbounded disagreement to equality on an eastern tail. In the second case, one cutoff on the common output tail excludes **every** word 0 1^(3m+1) 0. Otherwise a reset strictly east of an old disagreement would reconstruct equal parent bits westward through the common output and give equality at the chosen disagreement. This gives a nonlinear restriction on the merger case. It leaves the possibility of perpetual unbounded disagreement and the possibility of an eventual reset-free common tail. [Combined singleton theorem](Separation.lean)

The limit occupation has a different quantifier from occupation at the singleton seed. Every finite patch is realized at *some arbitrarily late absolute age*. Its necessary black cells can lie inside the expanding support of that row. The proofs supply no one finite absolute age realizing every site of an infinite patch.

## Return times and controls

* For any **finite set** of permitted travel times, if every strip admits a path between two fixed infinite rays in one of those times, the genuine starting ray reaches the target in a permitted time. A wrong target bit at site j after h ticks rejects that duration at every width at least j+h. Taking a maximum works for finitely many durations. A strongly connected component places no uniform upper bound on its travel times as width increases. [Open strips and full rays](Bridge.lean)
* If a genuine driven eastern half, including its boundary, has a common temporal period H at every site, it has a common spatial period of at most 3^H starting at the boundary. A masked pair has three states per temporal phase, and each column of masked pairs determines the one to its west. An infinite chain of preimages under a map on a finite set lies on a cycle. If two phases at lag q agree forever at the center and on the first H−gcd(H,q) eastern bits initially, they agree on the entire half. Finite propagation, the Fine–Wilf theorem, and left reconstruction give this last bound. It excludes a pair on a 3P-periodic eastern orbit at either lag P or lag 2P when the first 2P cells agree. A period for the center alone supplies no such clock for the half. [Spatial period](ReturnGap.lean) · [Phase collapse](OrbitControl.lean)
* If two actual singleton rows differ at x and their spatial XOR on [x,x+L] returns synchronously after h>0 ticks, it has at least 1+floor(L/(2h)) disagreements in that interval. A run of 2h agreements after a disagreement would propagate an isolated difference into its midpoint and prevent that return. [Proof and singleton edges](Ancestry.lean)
* The twelve-tick open-strip control reproduced 31 width-seven phase-zero rows in the mixed strongly connected component. The width-eight component projects onto 27 of them. The four removed masks are 30, 50, 64 and 114. These are finite-graph rows. [Baseline replay](evidence/baseline.log)
* Rule 150 on the actual singleton has a permanently black center. At ages 2 and 3 its eastern words are 0100 and 0110, sharing 01. For every width K these same two prefixes recur together one tick apart, arbitrarily late. A sufficiently large dyadic jump places the two translated copies of each finite initial patch outside the observation window and reproduces the original central copy. This exhibits infinite branches with genuine singleton ancestry in the linear control. Rule 30's reset-based phase bound uses its nonlinear OR. [Kernel-checked control](LinearCollision.lean)

## Exact open step

For each P>0 and a proposed periodic singleton center after N, one must exclude *all* pairs of cofinally recurring 4P-cell words with a common nonwhite 2P-cell prefix, or obtain another universal contradiction. The phase readback excludes a class for all P≥2. Further increases of K require an independent argument ensuring that no pair passes every phase and ancestry test. Neither a positive limiting capacity bound nor infinitely many black sites in a relative-time limit forces a forbidden black site at absolute age zero. The complete problem is `Ruliology.CellularAutomata.Rule30Prize.Problem1`. No complete claim or prize submission was made.

## Verification and provenance

Source and research direction are preserved for David Boyd (GitHub Bropdrop) with OpenAI Codex assistance. The baseline and the new qualification logs are separate. The reset language already appears in the official kit, including the original reset-free modules (Troyusrex, PR #53) and later additions by G.P.J.W. Quint with Gemini (PR #337). The earlier results concern zero-wall rows and multiple consecutive rows. Our merger statement concerns a single common output tail of two full-line predecessors. A reset in some row of a zero-wall history does not establish a reset at this specific tick and orientation. The proof also uses mathlib’s Fine–Wilf theorem and compactness. [Original reset-free contribution](https://github.com/WolframInstitute/Rule30PrizeKit/pull/53) · [Combined laws](https://github.com/WolframInstitute/Rule30PrizeKit/pull/337) · [Official reset language](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30ResetFreeRuns.lean) · [Official prize statement](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Prize.lean)

Use Lean 4.35.0 and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. From this repository, with the selected official kit's Lake dependencies available, run

```sh
cd studies/rule30-032
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```

The replay prepares the recorded baseline, assembles the new sources in dependency order, runs the official checker in partial-claim mode, invokes standalone leanchecker, and audits every local declaration and its transitive axioms. Two checkouts on the same host were used, at the official verifier pin 5fb591588cfa869bfdc47946799b5ddd70a903d1 and the kit revision 6289b3b984d26df4885564eced98164cad388bd2. The archived fork was independently reproduced before the new work and its prior manifest checked against public GitHub bytes. [Verification evidence](evidence/)
