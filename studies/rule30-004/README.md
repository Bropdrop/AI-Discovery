# RULE30-004 — The cost of a forbidden ancestor

**A uniform black-cell budget does imply a single finite ancestor for the entire center history.** Both halves of the initial row may be unknown and the positions may vary with the observation horizon. At the minimum possible budget, one finite prefix identifies the complete finite list of exact ancestors. This yields periodic candidates that require more black cells than the entire singleton row at any prescribed age. The universal exclusion of *every* periodic candidate for the actual singleton remains open.

## A concrete obstruction with an exact cost

The singleton at age one occupies sites $\{-1,0,1\}$. Its next four center readings, counting age one itself, are **1011**. Among *all* initial configurations on the infinite line containing at most three black cells, exactly two can produce this prefix.

| Black sites | First four center readings | Subsequent history |
|---|---|---|
| $\{-1,0,1\}$ | 1011 | Actual singleton history from age one |
| $\{-1,0,2\}$ | 1011 | The same entire history |

Here is why four readings suffice. The first bit forces a black origin. The next white bit forces a black left neighbor because the black center masks its right input. Those two cells alone give the wrong third bit. A remaining cell must lie within distance two of the origin, leaving the choices $-2,1,2$. The choice $-2$ gives **1010**. For the surviving pair, one more Rule 30 update produces left halves agreeing everywhere, with black sites $-2,-1$ on the left. Their right halves are the finite words 01 and 011 followed by white. The kit's controlled-response identity proves that these two right tails give identical center histories under the common left half. This step is what makes the finite observation decisive for the whole future. [Lean classification and trace equality](Ancestors.lean)

For **every** $k\ge4$, add one black cell at $-k$ to the age-one row. The first $k$ readings agree with the actual center. At relative tick $k$ they disagree, because the rightmost initial difference moves one step right per tick. Repeat these $k+1$ readings periodically. The resulting candidate has a finite prefix whose minimum ancestral population is **exactly four**, even with both initial halves free. The construction supplies the four-cell witness. The classification above excludes all configurations with three or fewer cells. For $k=4$ the periodic candidate begins **10110** and the actual age-one row gives **10111**. The exact cost concerns the first $k+1$ readings. Whether the entire periodic continuation has a finite realization of higher cost is a separate question. [Executable example](witnesses.py) · [Finite witnesses](evidence/witnesses.json)

## Compactness, König's lemma, and minimum population

For an arbitrary infinite binary history $b$, form a tree. A node at level $n$ is a pattern in the integer interval $[-n,n]$ with at most $K$ black cells whose Rule 30 center agrees with $b$ from tick 0 through tick $n$. Compute with a white exterior. Any completion beyond the interval gives exactly the same readings through that horizon by the radius-one light cone. The parent restricts the pattern to $[-n+1,n-1]$. With a dummy root the tree has finite branching everywhere.

If every level has a node, König's infinity lemma supplies a branch. Compatible restrictions define one configuration on the whole line. If it contained $K+1$ black sites, some finite interval would already contain all of them, contradicting the budget along the branch. Its center realizes $b$ because each finite observation uses one of the branch's intervals. Conversely a single finite realization supplies all the finite witnesses by truncation. Equivalently, the space of rows with at most $K$ black sites is closed in the compact product space of binary rows, and the center-history map is continuous.

The Lean proof establishes a stronger finite statement by induction on the remaining budget. It also allows finitely many bit flips relative to an arbitrary known reference row. Start with a finite set of committed flips. If its history gives a wrong bit at time $t$, any successful extension must introduce another flip in $[-t,t]$. Branch over these finitely many possible sites. Each branch consumes one unit. The maximum of the distinguishing horizons of the finitely many children is a common horizon at the parent. At zero remaining budget, the committed choice either realizes the history or has a finite wrong reading.

Suppose no row using fewer than $K$ edits realizes $b$. There is a finite $N$ such that every choice using at most $K$ edits and passing the first $N+1$ readings already realizes $b$ forever, with every edit in $[-N,N]$. If there is no solution at budget $K$, the finite search at that horizon is empty. If $K$ is minimal, it lists every optimal solution. An unspecified infinite history does not give an algorithm for deciding exact agreement and choosing this stopping time. For any *given* finite horizon the check is effective. Theorems `optimal_ancestor_isolation`, `physical_finite_ancestry` and `smallWords_spec` make the quantifiers explicit.

The uniform budget is essential. Every history has finite prefix witnesses of unrestricted weight, using the kit's whole-line realization followed by truncation. For the constant black history, the necessary populations exceed every fixed bound. A finite nonzero Rule 30 seed cannot have an eventually constant column, by an existing kit theorem.

There is also an exact topological statement. Fix a reference row and let $S_K$ consist of the distinct histories realizable with at most $K$ flips. The accumulation points of $S_{K+1}$ are precisely $S_K$. One spare flip at site $-k$ produces a distinct history whose first wrong reading occurs at any specified tick $k$. Conversely, for a history outside $S_K$, optimal isolation at level $K+1$ prevents distinct members of that level from matching arbitrarily long prefixes. This accounts for delayed errors even when the finite sets of sites on the two sides can change. See `derivative_budget`.

## Arbitrarily many forbidden ancestors at any singleton age

Fix the actual age $T$, a desired initial agreement horizon $H$, and a required excess $m$. There exists a finite continuation of the true readings through $H$ with two properties.

1. Every finite initial row producing the prescribed continuation needs at least $B_T+m$ black cells, where $B_T$ is the actual number of black cells at age $T$. Both halves are free in this bound.
2. Fixing the actual positive half, left-permutive reconstruction of **any** extension forces at least $m$ specifically marked black cells strictly left of $-T$. Every one of those sites was white in the singleton evolution.

To construct it, begin with the true age-$T$ row. Suppose a finite word already excludes costs strictly below $k$. Apply optimal isolation to the history of the current constructed row at level $k$. Add a black cell so far to the left that both the old observed history and the isolation horizon have passed before its signal reaches the center. Any witness costing at most $k$ that matches this new history through the first altered bit would have to realize the old history forever. It therefore fails at that bit. Each iteration increases the certified lower bound by one. Taking $B_T+m$ steps suffices, without assuming the original age-$T$ row was itself optimal. The added sites may all be taken beyond $-T$. Enlarge the final horizon to include their depths. With the original right half fixed, the triangular inverse now fixes those sites for every continuation. This argument uses finite branching with two unknown sides for the lower bound and Rule 30 left-permutivity for the forced locations.

If the resulting word ends at relative tick $N$, **every period $P>N$ admits excluded candidates** by completing a $P$-letter block arbitrarily and repeating it. All $2^{P-N-1}$ completions carry the same obstruction. The period need not be least. This proves existence of families of exclusions for arbitrarily large periods and transients. It gives no bound making *all* $P$-periodic continuations fail. See `force_ancestral_budget`, `singleton_forbidden_word` and `periodic_completions`.

There is a separate counting bound. At most $\sum_{j=0}^K {2P-1\choose j}$ distinct $P$-letter temporal words can arise from at most $K$ initial black cells. Restrict the seed to the light cone for the first $P$ readings and count the subsets of the $2P-1$ sites. This upper bound counts finite observations and applies to pure periodic candidates from any chosen starting age. At fixed $T$, taking $K=B_T$ leaves at most a polynomial in $P$ among $2^P$ candidate period words. A small surviving fraction still allows the one word read by the actual singleton. See `periodic_word_count_bound`.

## What a genuinely periodic singleton center would require

Assume the actual center has period $P>0$ from age $s$. Let $m$ be a lower bound on the number of black cells needed, with unrestricted initial positions, to realize its complete history starting at $s$. There is a radius $N$ such that for every $d>N+s$ divisible by both $P$ and $2^{2s}$, the row at $s+d$ contains **at least $B_s+m+1$ black cells**.

Three disjoint observations give the bound. The central interval $[-N,N]$ must contain at least $m$ black cells. Otherwise it could be truncated to a candidate passing the finite isolation test below that cost, since the future center readings agree at the two ages. On the right, the row at age $s$ reappears translated by $d$ on $[d-s,d+s]$. Indeed the cell at any site $i$ at age $s$ lies on right diagonal $s-i\le2s$, whose period divides $2^{2s}$. Finally the expanding left boundary contributes its black cell at $-(s+d)$. This uses both expanding edges and the periodic candidate's ancestral cost at once. The required population growth is compatible with the known bounds on actual rows. See `phase_return_population`.

**Remaining obstruction.** The forbidden-word construction chooses a future bit that forces the ancestral cost up. The actual period word would choose its own future bits. To exclude it by this route one must prove, for *every* proposed periodic extension passing the age-$T$ screen, a forced exterior black cell, or a finite prefix exceeding the actual available budget. A budget excess is sufficient and can be stronger than necessary because another small seed may produce a different history. The two globally identical histories in the table show why uniqueness of a finite ancestor cannot be presumed.

## Adversarial controls, attribution and reproduction

The RULE30-003 ether-wall and empty-right alternating orbits remain kernel-checked in both cumulative replays. Left-infinite rows need not satisfy a finite population budget. Each finite shadow of the ether wall may use a different budget. The alternating orbit with the singleton's exact right half differs at site $-1$ and its ultimate left finiteness remains undecided here. Distinct finite seeds also can produce the same center forever. Both members of the age-one pair are kept in the exact classification.

König's lemma and compactness of finite-alphabet configuration spaces are classical. The registry contains earlier weight-budget König criteria for constrained zero-boundary systems, as well as finite-root tests for fully known Rule 30 rows. The kit supplies the controlled-response relation, right-diagonal periods, single-seed evolution and left-permutive reconstruction. The present statements concern arbitrary whole-line center histories, minimum-cost isolation, forced periodic completions and the age-one classification. The historical comparison establishes no claim of priority. David Boyd (Bropdrop / The Wolfpack) directed the investigation. OpenAI Codex developed the proofs and carried out the replays. Prior contributors and source records are credited in the archived registry and the preceding studies. [Historical review and sources](evidence/sources.json) · [Official prize kit](https://github.com/WolframInstitute/Rule30PrizeKit) · [Jen](https://doi.org/10.1007/BF01010579)

To reproduce from the repository or evidence ZIP, retain all four sibling study directories. Use Git, elan, Python 3 and GNU shell tools. The official setup downloads the pinned dependencies.

```sh
cd studies/rule30-004
sha256sum -c SHA256SUMS
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git /tmp/rule30-004-kit
git -C /tmp/rule30-004-kit checkout --detach 5fb591588cfa869bfdc47946799b5ddd70a903d1
sh /tmp/rule30-004-kit/setup.sh
./replay.sh /tmp/rule30-004-kit
```

The script checks all prior study manifests, assembles one submission module, runs the official checker in partial mode, invokes standalone `leanchecker`, audits every local declaration transitively and reproduces the adversarial examples. Two isolated kit checkouts were used on the same machine with the same pinned toolchain. Both runs accepted 94 designated partial theorems, including the 76 prior ones. All 706 local declarations passed the transitive audit with only standard Lean axioms. The official target is the negation of eventual periodicity of the actual center. This development does not prove it. [Primary replay](evidence/replay-primary.log) · [Separate checkout replay](evidence/replay-independent.log) · [Baseline evidence](evidence/baselines.json)
