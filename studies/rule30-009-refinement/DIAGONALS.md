# Exact clocks of the singleton's left diagonals

Write $D_j(t)=u(t,j-t)$. The kit proves a common eventual period $2^u$ through depth $6u$. The preceding study gave the explicit onset $12(2^u-1)$. Here the bound becomes **$10(2^u-1)$** for every $u$, with an exact recursive method for finding the least period and earliest onset at any individual depth.

## Exact extension of a pair

Put $a=D_j$, $g=D_{j+1}$ and $x=D_{j+2}$. The singleton recurrence reads $x(t+1)=a(t)\oplus(g(t)\lor x(t))$. Suppose $P$ and $T$ are the least joint positive period and earliest joint settling time of $(a,g)$. Set $e(t)=x(t+P)\oplus x(t)$. For every $t\ge T$,

$$e(t+1)=(1-g(t))e(t).$$

A black gate resets the discrepancy. A white gate passes it unchanged. This gives the exact joint clock of $(g,x)$.

| Condition | New joint period | New joint onset |
|---|---:|---:|
| $e(T)=0$ | $P$ | $T$ |
| $e(T)=1$ and the first black input is $g(T+r)=1$ with $0\le r<P$ | $P$ | $T+r+1$ |
| $e(T)=1$ and the gate word of length $P$ is white | $2P$ | $T$ |

In the last case the output complements at lag $P$ on every tick from $T$. The mismatch is the parity of $a$ in one full period. In the reset case the mismatch lasts through tick $T+r$. To see that the new pair cannot acquire a smaller clock or settle earlier, recover $a(t)=x(t+1)\oplus(g(t)\lor x(t))$. Any clock of $(g,x)$ is a clock of $(a,g)$ from the same tick. For any eventually periodic one-sided word, the shifts preserving the repeated cycle form a subgroup of its finite cyclic group. Its least positive period divides every period. Moreover, a smaller eventual period works from any earlier onset of another period: shift both compared ticks forward by a sufficiently large multiple of the earlier period. These facts justify the period and onset minima in the table, including the doubling case.

Start with $D_0$ always black and $D_1$ white at age zero and black thereafter. For each new depth use the two predecessor traces and $x(0)=0$. One traversal of their joint period determines the mismatch and finds the first reset. To recover the *individual* least period, take one settled output cycle and repeatedly halve it while the two halves are identical. To recover the individual onset, scan backwards until the preceding bit differs from its translate by that period. It may precede the joint onset. For example, $D_2$ has prefix $0,1$ followed by all zeros. Its transient matters even though its eventual gate word is white. The formal finite rotation and onset tests apply to any candidate period including odd periods. The executable classifier implements the proved recurrence and these finite tests. It is an independently tested Python implementation, not a compiled Lean program. [Exact proofs](Refinement.lean) · [Per-depth classifier](classify.py)

## Uniform improvement

A period increase costs zero extra ticks. Consider six additional depths with incoming cap $P$ and outgoing cap $2P$. If every new coordinate retains $P$, they cost at most $6P$. Otherwise, let $r$ be the number of retained-clock steps before the first increase. The first $r$ cost at most $rP$, the increase costs zero, and the remaining $5-r$ steps cost at most $(5-r)2P$. The kit's depth cap guarantees the longer clock suffices for each of those steps. The total is at most $10P$. From the constant depth-zero boundary, summing over $P=1,2,4,\ldots,2^{u-1}$ gives $10(2^u-1)$. The result directly improves the sufficient age for identifying equal source-ray samples. It does not assert that this common upper bound is attained.

## Where a broken clock reappears

Suppose the two input diagonals have eventual period $P$ and $D_{j+2}$ breaks it. The official twin theorem makes $D_{j+1}$ eventually white, $D_{j+3}$ eventually black, and $g'=D_{j+4}$ anti-periodic at lag $P$. Eventually $g'(s+1)=\neg D_{j+2}(s)$. The kit's inhibition law gives $z(t+1)=\neg g'(t)\land\neg z(t)$ for $z=D_{j+5}$. These are inputs to the following conclusions.

- The black phases of $z(t)$ and $z(t+P)$ are disjoint. At each step exactly one of the two driving phases can emit black. If the two outputs agree, both are white and exactly one turns black at the next tick. Two consecutive agreements are impossible.
- $z$ has eventual period $2P$ by a reset from its black and anti-periodic inputs. It fails period $P$. For $P=2^u$, its eventual periods are precisely the multiples of $2^{u+1}$, including candidates containing arbitrary odd factors. The four-cell gate beginning at depth $j+1$ reports $\neg D_{j+2}$ on its settled tail.
- For every $u$ the actual singleton has some $z$ at depth strictly greater than $6u+3$ and at most $2^{2\cdot2^u}+3$ with the disjointness and two-tick coverage above. One depth and one onset work for *all* odd multiples of $2^u$ simultaneously. Use the kit's first failed common period, then apply the new result three places beyond the break. The bound confines a spatial witness. It does not place that witness on a given observation ray.
- If the lagged $z$ bits agree at tick $s+1$, their discrepancy at $s+3$ equals $D_j(s)$ for every sufficiently late $s$. Starting from two white bits, two applications of inhibition detect exactly a change in $g'$; its two values are complements of consecutive $D_{j+2}$ bits. The white gate on $D_{j+1}$ makes that change equal to the older driver $D_j(s)$. Thus perpetual loss on one sampling parity forces this driver white on the opposite parity.
- The abstract periodic drive $g'=0011$ with inhibited output $z=0100$ and lag 2 satisfies the same exact inhibition law. Every even tick agrees and every odd tick disagrees. The control demonstrates the effect of time subsampling. The separate singleton counterexample in the moving-frame manuscript demonstrates cancellation in the actual total.

The kit already proves resetting, white accumulation, twin anti-periodicity, post-white inhibition and the eventual depth cap. This study uses those results to obtain exact onset costs, the six-step bound, phase coverage at the inhibited descendant and the two-tick return law. The source and attribution review support this comparison to the pinned kit. They establish no global historical priority. [Official reset laws](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30LeftReset.lean) · [Official twin and inhibition laws](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30LeftAntiPeriod.lean) · [Moving-frame analysis](README.md)
