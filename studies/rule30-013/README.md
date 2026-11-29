# RULE30-013 · The first observations that isolate the western edge

For each of the two prescribed singleton comparisons, a finite combination of center observations equals the single coordinate at the western edge on the **whole** initial packet interval. This includes the comparison whose RULE30-012 readout was zero. Each new observation horizon is minimal for isolating that coordinate with the fixed divided-difference operator. The universal exponent-progression problem remains open.

## Exact separation and minimality

Take $A=2^i+1$, $B=2^j+1$. The trial inputs are the $2B+1$ bits at $[-B,B]$, extended by zero. For the actual input $z(x)=u(A,x)+u(B,x)$ the bit $z(-B)$ is one. If $O_t$ is the observation mask at relative tick $t$, its readout on $z$ is $c(A+t)+c(B+t)$. All additions below are in the binary field. The same two singleton histories determine every gate.

| Exponents | $B$ | Ticks whose masks sum to the single coordinate at $-B$ | Earliest possible final tick |
|---|---:|---|---:|
| $(1,3)$ | 9 | 5, 7, 8, 9, 10, 16 | 16 |
| $(2,4)$ | 17 | 2, 3, 4, 7, 9, 10, 13, 14, 15, 16, 17, 18 | 18 |

For $(2,4)$ the additional tick 18 eliminates the entire eastern correction together with all western sites other than $-17$. The earlier reduced row still has readout zero. Each new certificate has readout one on the singleton. Lean proves the coefficient at **each** packet site and independently checks both XORs of center bits. Its packed implementation of the time-dependent trial evolution is proved equal to the baseline operator before any finite check. [Lean source](Separation.lean)

Minimality has a short dual certificate. At $(2,4)$ the trial vector supported on $\{-17,-16,6\}$ has western edge one but every observation through tick 17 is zero. At $(1,3)$ the corresponding trial support is $\{-9,-5,-4,-2,2,7\}$ and every observation through tick 15 is zero. A sum of those earlier masks must vanish on that trial, so it cannot equal the western coordinate. The trial vectors are perturbations of the frozen linear operator. The controls also check that each trial is supported inside the corresponding actual packet's set of ones. This minimality statement concerns isolation of the coordinate. Individual center mismatches can occur earlier.

## What later rows can add

Restrict all masks to $[-B,B]$. The western block of $O_0,\ldots,O_B$ is invertible because $O_k(-k)=1$ and earlier rows vanish there. For each $n>B$, use those first $B+1$ rows to clear every western site in $O_n$, obtaining an eastern row $H_n$. Write the baseline western-edge row as $e_{-B}+v$, with $v$ eastern. Then exact isolation through horizon $N$ is possible precisely when $v$ belongs to the span of $H_{B+1},\ldots,H_N$. Indeed, subtract the specified post-edge rows from any candidate combination. The invertible western block uniquely fixes the remaining combination of early rows. This test runs on one common packet and introduces no additional western inputs.

More generally the dimension of the purely western row space is the full rank minus the rank after restriction to the east. For $(2,4)$ these ranks go from $(18,4)$ at tick 17 to $(19,4)$ at tick 18. At $(1,3)$ they go from $(12,3)$ at tick 15 to $(13,3)$ at tick 16. Each final tick adds a western constraint while the eastern rank stays fixed. Lean verifies the separation and dual certificates. Python computes the ranks by binary elimination. [Reproducible controls](controls.py) · [Output](evidence/controls.log)

## Eastern constraints over arbitrary observation intervals

Write the divided-difference update as $h'=h_{-1}+m h_0+r h_1$, where $m_t(p)=1+u(A+t,p+1)$ and $r_t(p)=1+u(B+t,p)$. For an observed center history $y$, evolve zero initial data with center overwritten by $y$ at each tick. Subtract that evolution's predicted next center from $y_{t+1}$ and call the result $I_t$. This is a linear row operation with coefficient one on $y_{t+1}$, using only earlier readings for the correction. By superposition $I_t$ equals the center prediction from the complementary evolution with the true initial data off the center and its center clamped to zero.

For an arbitrary input supported in the east, that complementary evolution $H$ vanishes on the entire nonpositive half. Thus
$$I_t=r_t(0)H_t(1),\qquad H_{t+1}(1)=m_t(1)H_t(1)+r_t(1)H_t(2).$$
A closed center gate immediately gives a purely western row. There are also such rows with **both endpoint gates open**. Over an interval $[s,s+k]$, multiply the successive $m_t(1)$ to obtain $g$. Track possible injection from site two by a Boolean flag initialized to zero and updated to $r_t(1)\lor(m_t(1)\land\mathrm{flag})$. If the final flag is zero, then $I_{s+k}+g I_s$ annihilates every eastern input when both endpoint center gates are open. This includes a reset that kills old injections. The proof is induction on the displayed site-one recurrence. See `east_cancel`.

On an actual white-center run of the older singleton, once site one is black it stays black to the end of that run, since its update there is the OR of its previous value and site two. Throughout that suffix $r_t(1)=0$. All its normalized eastern readings are multiples of one bit, giving eastern rank at most one across that suffix, regardless of its length or position relative to $B$. The western parts of the resulting rows can still be dependent on the finite packet interval. This linear statement about **all trial inputs** uses the physical white-run mechanism also studied in [RULE30-006](../rule30-006-transfer/README.md).

## A limit of the dyadic closed-gate argument

For $j\ge1$ and any $A<B=2^j+1$, follow a trial pulse initially at the outermost east site $B$. The older cell just inside the eastern boundary, at site $B-1$, is black at time $B$. The fastest inward ray therefore dies in one tick. The ray delayed by one tick starts with coefficient one at $B$ at relative tick one, because the younger cell at $B+1$ is white. From then on its two other predecessors are on the dead ray or outside the pulse cone. Its coefficient at space $B-k$, tick $k+1$, is exactly

$$\prod_{s=1}^{k}\big(1+D_{2B}(B+s)\big),\qquad D_h(t)=u(t,h-t).$$

In particular this is the eastmost coefficient of the center observation at $k=B$. The right-diagonal clock gives an **unbounded prefix of ones** in that product. For $2s\le j$, the older bit at $(B+s,B-s)$ is $R_{2s}(2^j+1+s)=R_{2s}(1+s)=D_2(1+s)=0$ for $s\ge1$. Thus the delayed pulse survives through tick $\lfloor j/2\rfloor+1$. This is propagation near the eastern boundary. Later gates on the same diagonal determine arrival at the center. If the full product is one, correction by any combination of the first $B+1$ rows cannot remove that new outermost coefficient, since every one of those rows vanishes there. If it is zero, other eastern columns may still obstruct isolation. [Verified diagonal product and prefix](Separation.lean) · [Official diagonal clocks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)

## Qualification and remaining obstacle

For every onset $M$ and $d>0$ we still need some admissible pair $M<i<j$, $i\equiv j\pmod{2d}$, and a combination with odd actual readout. Exact western-edge isolation is sufficient. So is a reduced eastern correction of even actual parity. We have no uniform proof of either. The two controls show the original fixed-mask parity can be odd even when exact separation becomes possible one tick later. They give no recurrence of successful exponent pairs.

For additive Rule 150 reflection makes the two boundary pulse columns identical at the center for every horizon. The western edge alone cannot be extracted on a symmetric interval. Rule 102 lacks the left-input coefficient that protects the western pivot. The earlier singleton cancellation and periodic-background examples and the two original RULE30-012 readouts were replayed as controls. [Controls log](evidence/controls.log)

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived the results and performed the formalization and verification. The direct parent module is checked by SHA-256 and imported in the pinned Wolfram kit at commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`. Run `bash replay.sh /path/to/Rule30PrizeKit` and `python3 controls.py` in this directory. Both kit checkouts used the same host and Lean 4.35.0 compiler. The official checker ran in partial-claim mode. [Primary replay](evidence/primary.log) · [Separate checkout replay](evidence/independent.log) · [Baseline](https://github.com/Bropdrop/AI-Discovery/tree/7ff7c25b08e9b40a6449dbe0fb37850ed76f9bed/studies/rule30-012)
