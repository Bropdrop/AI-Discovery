# RULE30-002 · Structural nonperiodicity

**Partial results for Wolfram Rule 30 Prize Problem 1.** Bropdrop / The Wolfpack supplied the research direction. Codex (OpenAI, GPT-6 family) developed the arguments, implementation and replay. The single black seed and Wolfram's definition of the center apply throughout the single-seed theorems. Problem 1 remains open in this study. [Official problem](https://rule30prize.org/) · [Lean source](Structural.lean)

The strongest unconditional result is a finite certificate at **every degree and every starting time** for a pair of observable sequences. Under a hypothetical periodic center the failure localizes to the closed-left parity, to a fixed white phase on both adjacent columns, and to a parity of events at the next boundary. A separate theorem identifies the exact error that a periodic candidate must eventually make to settle the prize. A purely periodic candidate can first make that error at any prescribed tick.

## What would settle the prize

Write $u_i(t)$ for site $i$, $c=u_0$, and $M(t)=(1-c(t))u_1(t)$. Addition in the proof is XOR and multiplication is AND. RULE30-001 proved that $M$ equals an observable calculated wholly from the left half at two successive times. It also proved that, under period $P$ after $T$, every sufficiently late base-$b$ repunit gap contains a white tick $s$ where $u_1(s)\ne u_1(s-P)$. Here $R_0=0$ and $R_{k+1}=1+bR_k$, with $b\ge2$. [Baseline proofs and definitions](../rule30-001/Rule30Submission.lean)

| Route | Established | Missing implication |
|---|---|---|
| Driven halves | For every proposed trace starting black, agreement through tick $n$ is equivalent to zero parity defect at all ticks below $n$. | Prove that every eventually periodic proposal incurs a defect somewhere. This is necessary and sufficient. |
| Rational generating function | For each $d$ one explicit prefix separates all degree-$d$ fractions for the center **or** all such fractions for $M$. Both streams can be restarted at any time. | Prove finite separation on the center alone at every $d$. RULE30-001 proves that statement equivalent to Problem 1. |
| Propagation from a period hypothesis | One fixed white phase carries a nonperiodic signal on both neighbors. The parity of second-bond events across full periods on that phase is nonperiodic too. | Show those signals cannot coexist with the two finite halves actually reached from the seed and the center update at every tick. |
| Spatial balances | An exact weighted balance holds on every interval. Two-periodic weights exhaust the weights that remove the interior term for the specified one-step current. The dyadic adjoint kernel and time-evolution sources are explicit. | Control the nonlinear source contributions along the actual orbit strongly enough to force a nonzero central error. |

### Finite certificates for two observed streams

Let $S_b(x)=\sum_{t\ge0} b(t)x^t$ over $\mathbf F_2$. A prefix of length $N$ **separates degree $d$** if for every $U,V$ with degrees at most $d$ and $V\ne0$, some coefficient of $U-VS_b$ below $N$ is nonzero. The definition includes denominators divisible by $x$ and includes zero numerators. A separation assertion excludes every admissible fraction on one stream.

Fix any restart $A\ge0$. For the two suffixes $c(A+\cdot)$ and $M(A+\cdot)$, at least one separates degree $d$ at length
```math
N=A+2(d+1+3^d)+d+1.
```
This is an upper bound on the number of coefficients read **from the restart**. The bound also holds at $d=0$.

Suppose both tests fail and choose a polynomial pair for each stream. Put $D=\deg V$, let $v$ be the lowest nonzero coefficient index of $V$ and set $w=D-v$. At index $t+D$, for $d<t$ and $t+d<N$, the numerator has vanished. Terms with denominator index below $v$ vanish, while its coefficient at $v$ equals one. Thus the bit at $t+w$ is determined by the previous $w$ bits, including the case $w=0$. This coefficient argument uses no rational inverse. Two equal windows of $d$ bits in one stream extend by this recurrence while the indicated indices stay inside the prefix. The proof uses strong induction so that registers of different widths can be compared at the same two starts.

Each joint reading $(c,M)$ is one of $(0,0),(0,1),(1,0)$. Among the $3^d+1$ joint windows at relative starts $d+1$ through $d+1+3^d$, two must match. Write their absolute starts as $x<y$. Both recurrences propagate that match for offsets $0$ through $y$ inclusive. The stated $N$ covers the largest coefficient index used. The masked window theorem reconstructs the same bit at position $-y$ at times $x$ and $y$. That bit is outside the earlier light cone and black on the later left edge. This contradiction proves the disjunction. The Lean proof checks the strict last coefficient bound. [Masked reconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)

If the center has period $P>0$ after $T$, a single-stream result holds for **each** restart $A\ge T$. The suffix $M(A+\cdot)$ separates degree $d$ by length
```math
N_M=A+2(d+1+P2^d)+d+1.
```
Take $2^d+1$ windows of $M$ separated by $P$ ticks. Two agree and periodicity already supplies center agreement at every subsequent offset. Reconstruction gives the contradiction. These results use arbitrary-degree reasoning. The old degree-512 inverse experiment concerns a different polynomial orientation and provides no hypothesis here.

### Where the discrepancy goes

Assume the actual center has period $P$ from $T$. If $M$ were eventually periodic, it and $c$ would share some positive period $Q$ and a common tail. RULE30-001 gives an $M$ discrepancy at lag $Q$ in every sufficiently late repunit gap, a contradiction. If every phase subsequence $m\mapsto M(T+r+mP)$ were eventually periodic, the finite family would have a common transient and a common multiple of its periods. Interleaving the phases would make $M$ eventually periodic. Hence one fixed $r<P$ has a nonperiodic subsequence. Its center bit must be white because $M$ vanishes on every black phase.

At $t_m=T+r+mP$, the center update gives $u_{-1}(t_m)=c(T+r+1)+u_1(t_m)$. Also $M(t_m)=u_1(t_m)$. The two neighbors therefore carry the same nonperiodic signal up to one fixed complement. This conclusion permits any number and arrangement of white phases.

Define $B_i(t)=(1-u_i(t))u_{i+1}(t)$. The update gives
```math
u_i(t+1)+u_i(t)=u_{i-1}(t)+B_i(t).
```
Summing over $P$ consecutive ticks telescopes. At site 1 and start $t_m$ the left-input sum is a fixed parity of the center word. Thus the XOR derivative of $m\mapsto u_1(t_m)$ is the parity of $B_1$ in that period block plus one fixed bit. A binary sequence with eventually periodic XOR derivative is eventually periodic, since integration across two derivative periods cancels the accumulated bit. This proves that the successive block parities of white-to-black bonds between columns 1 and 2 are nonperiodic. Independently, at the specific white witness $s$ in **each** late repunit gap, the center parity and second-bond parity on $[s-P,s)$ differ. The theorem locates $s$ in the gap and allows the observation block to begin before its left endpoint. [Decimation and XOR integration](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/equivalents/Rule30Equivalents/TransformsSeeds.lean)

### Which spatial weights give a pure boundary balance

For a row $u$, set $e_i=u_i(1-u_{i+1})$ and $(Lu)_i=u_{i-1}+u_{i+1}$. The exact update is $u_i(t+1)+e_i(t)=(Lu(t))_i$. For any spatial weight $w_i\in\mathbf F_2$, put $J_i=w_i u_{i-1}+w_{i-1}u_i$. Expansion gives
```math
w_i (Lu)_i+(Lw)_i u_i=J_i+J_{i+1}.
```
Summing on $[a,a+n)$ leaves $J_a+J_{a+n}$, including for the empty interval. The interior term vanishes for every row and interval exactly when $w_{i+2}=w_i$. For necessity, use a singleton interval with its site black. Even if the tests are restricted to the single-seed evolution, both expanding edges are black and every integer site is tested at some time. There are four one-step weights, the independent choices on even and odd sites. Adjoining adjacent intervals cancels their shared currents. This classification concerns this particular linear weight, prescribed run-end subtraction and current.

At $h=2^k$, repeated squaring over $\mathbf F_2$ gives $(L^h u)_i=u_{i-h}+u_{i+h}$. The two mixed paths cancel at each squaring. Its kernel on all integer-indexed weights consists exactly of weights with $w_{j+2h}=w_j$. For the nonlinear orbit define $S_0=0$, $S_{j+1}=LS_j+e(t+j)$ for a fixed start $t$. Induction gives $u(t+h)=L^h u(t)+S_h$. At the center the two endpoints are explicit, but the parity of accumulated interior run ends still depends on the evolving rows. Dropping these sources would change the cellular rule. [Prior edge-source decomposition](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e876555d4dc858551efc504c1673cf969c/lean/Ruliology/CellularAutomata/Rule30EdgeSourcePulse.lean)

### An exact local test for every candidate center

Given a proposed bit sequence $b$ starting black, force $b(t)$ at the origin and run Rule 30 at all other sites, initially white. Let $L_t$ and $R_t$ be the resulting nearest neighbors. Evaluate the closed-left observable $M_b$ by taking the parity of the forced next row through site zero and adding the old internal run ends through site $-1$. All sums are finite by the moving light cone. The flux calculation on $[-t-1,0)$ gives
```math
M_b(t)=b(t+1)+L_t+b(t).
```
The two-half parity defect is consequently
```math
D_b(t)=M_b(t)+(1-b(t))R_t=b(t+1)+\operatorname{Rule30}(L_t,b(t),R_t).
```
When $b=c$, the forced halves are the actual halves and $M_b$ is precisely the baseline observable. If the proposed trace agrees through tick $t$, all cells agree there by induction on time. Hence $D_b(t)=0$ exactly when its next bit is correct. Inducting again shows that agreement through $n$ is equivalent to $D_b(s)=0$ for every $s<n$. The official prize statement is therefore equivalent to a single finite defect somewhere for each eventually periodic $b$ starting black. This uses the exact single seed, including the transient's effect on both halves.

**Refutation of a uniform finite horizon.** For any specified $n$, build the repeating word of length $n+2$ with letters $c(0),\ldots,c(n),1-c(n+1)$. It agrees through $n$, has zero defects below $n$, and has a defect at $n$. Its period need not be primitive. The construction even uses a periodic candidate from tick zero. These are forced histories up to their first error. Combining the tested identities has supplied no argument that a hypothetical periodic candidate cannot continue to pass forever.

## Historical and adversarial review

The dated public registry snapshot contains 466 entries. We screened the published titles, abstracts and headline declarations and reviewed the pinned kit alongside upstream commit `ea5d70e876555d4dc858551efc504c1673cf969c`. Search terms, matching records, selected abstracts, authors, statuses and identifiers are preserved. No priority claim follows from an absent literal match. [Screening record](evidence/historical-review.json) · [Registry snapshot](evidence/submissions.json.gz)

| Prior result | Relationship to RULE30-002 |
|---|---|
| Jen's reconstruction and uniqueness of an eventual periodic column, with the kit's masked window refinement | Supplies the white/black moving-edge contradiction. The other columns may be nonperiodic while one exceptional column remains. [Jen 1986](https://doi.org/10.1007/BF01010579) · [Jen 1990](https://doi.org/10.1016/0167-2789(90)90169-P) |
| Rowland's dyadic diagonal structure and Hattori–Takesue's additive-current criteria | Prior foundations for diagonal reasoning and currents. Neither supplies a period bound for the moving center. [Rowland](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) · [Hattori and Takesue](https://www.sciencedirect.com/science/article/pii/0167278991901508) |
| The kit's coupled halves, single-free-phase aperiodicity, XOR mirror work and Lowry's masked-future counts | Known antecedents of gluing, phase selection and finite-state counting. The explicit ternary rational-prefix horizon, finite first-defect test and guaranteed nonperiodic second-bond block parity for an arbitrary proposed word are the statements proved here. [Coupled halves](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Coupled.lean) · [Free phases](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261105-cf9582) · [XOR mirror](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-515c76) · [Masked forks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e876555d4dc858551efc504c1673cf969c/lean/Ruliology/CellularAutomata/Rule30MaskedForkRate.lean) |
| Condrey's run ends, Lowry's edge-source pulses, subsequent phase-selected arrivals, and the kit's classifications of cyclic local conservation | The driven-wave decomposition and Frobenius identity have antecedents. Our weighted classification allows nonconstant spatial weights and finite intervals after subtracting a specified nonlinear source. The second-bond statistic counts directed 01 bonds over one temporal period. Earlier source-arrival analyses also obtain aperiodicity under special center words. [Run ends](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-21dc25) · [Dyadic pulses](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-7d87d3) · [Alternating phases](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-6af182) · [Cyclic parity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e876555d4dc858551efc504c1673cf969c/lean/Ruliology/CellularAutomata/Rule30ProductParity.lean) |
| Forbidden-word and finite-register work | Verified run propagation excludes some dense or sparse words. A certified lower bound on transient plus recurrence order leaves arbitrary transients possible. In this study a finite register appears because a proposed coefficient relation determines later bits inside a certified window. [Black runs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-a963b5) · [Sparse words](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-f1c87a) · [Recurrence bound](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-3041db) |

The v0.4.0-rc.1 repunit recurrence enters through the verified open-gap discrepancy theorem. Its infinite-support rigidity theorem requires a support condition that already fails for the actual center. Its finite certificates for specified drivers provide no center-only degree estimate. The present finite certificate follows from the Rule 30 update, the finite alphabet of observed pairs, and the moving left edge. The reviewed sources establish precedents for the constituent techniques. Historical priority for the precise combinations remains unestablished. [Release connection and counterexamples](../rule30-001/README.md)

## Reproduction and preservation

Start from the public official kit at commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`. Install the kit's dependencies with its setup instructions and place the pinned Lean 4.35.0 tools on PATH. In this study directory run

```bash
sha256sum -c SHA256SUMS
./replay.sh /absolute/path/to/Rule30PrizeKit
./compare-baseline.sh /absolute/path/to/Rule30PrizeKit
```

The replay script checks the pins and baseline manifest and assembles the official single module in a temporary directory. It runs the official partial checker with all 22 baseline and 20 RULE30-002 headline theorems, the separate Lean checker executable, and a transitive axiom traversal over all local declarations. The independent run recompiles the assembled source in another public kit checkout on the same machine. Both use the same pinned compiler and external package cache. The finite experiment independently simulates the infinite white exterior with packed integers, tests all 511 black-start words of lengths 1 through 9, checks 96 prescribed first errors and 6,500 temporal cut windows, and enumerates small rational tests including denominators divisible by $x$. An eight-site ring is used only for a separate exhaustive test of the wave-operator algebra. [Primary replay](evidence/replay-primary.log) · [Independent replay](evidence/replay-independent.log) · [Experiment](evidence/experiment.json)

The final receipts verify **273** declarations and list exactly the standard transitive axioms `propext`, `Classical.choice` and `Quot.sound`. The official prize-target list is empty. Both earlier transcripts of the four-symbol bound are archived in `evidence/development`. The final three-symbol encoding uses the white-center mask to shorten the bound. [Preserved baseline comparison](evidence/baseline-declarations.log) · [Public baseline retrieval](evidence/baseline-public.json) · [Source manifest](SHA256SUMS)
