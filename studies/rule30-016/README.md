# RULE30-016 · The nonlinear bond kernel for singleton age pairs

For any singleton ages $A,B$ with $B\ge A+2$, the common kernel of the spatial bond equations on the original packet interval $[-B,B]$ is the line spanned by the actual difference packet. A finite family of $2B$ bonds already has this kernel. Its pivots cover the packet from the western boundary through its penultimate eastern site. The eastern boundary bit fixes the single remaining degree of freedom.

Consequently, no further homogeneous linear identity valid on the actual packet can increase the bond rank. An ordinary observation that detects the physical packet would increase it by one. Whether such an observation occurs at the **fixed center** for a suitable pair in each required exponent progression remains open. [Lean source](Rigidity.lean)

## Diagonal separation from the cellular update

Write $u(t,x)$ for the singleton evolution and $R_h(t)=u(t,t-h)$ for its right diagonal of depth $h$. The maximum number of consecutive white ticks on this diagonal is exactly $\lceil h/2\rceil$. The initial white run attains the bound by finite propagation, and the diagonal enters the black left edge or the adjacent black site at tick $\lceil h/2\rceil$. For the upper bound use
$$
 R_{h+2}(t+1)=R_{h+2}(t)\oplus(R_{h+1}(t)\lor R_h(t)).
$$
At any black tick of $R_h$, $R_{h+2}$ is black either then or one tick later. The depth-zero diagonal is always black and depth one alternates. Induction gives a black tick at offset at most $\lceil h/2\rceil$ in every window. This argument uses the OR in Rule 30. [Official diagonal recurrence and periods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)

Fix any ray $x=r+s$, where $-B\le r\le B$ and $s$ is the elapsed time. The older background has depth $n=B-r$. If $r\le A$, the younger has depth $h=A-r\le n-2$. At any sufficiently large multiple $C$ of $2^{2B}$, the older diagonal repeats its initial white run of length $\lceil n/2\rceil$, by the kit's period $2^n$. During this run the younger diagonal must turn black at least once because its maximum white run is strictly shorter. For $r>A$, the younger background stays white along the ray and the older diagonal has a black tick at offset $\lceil n/2\rceil$ from the reset. This also covers $n=0$. In either case the physical discrepancy is one somewhere on the ray. The Lean proof takes $C=(B+1)2^{2B}$, giving a shared elapsed-time horizon $H=C+B$. The bound serves to prove finiteness. Computing that many rows is unnecessary.

## Constructing independent equations on one initial packet

Let $d_s(x)=u(A+s,x)\oplus u(B+s,x)$, and let $P_s z$ be the trial $z$ carried by the RULE30-015 divided-difference operator through $s$ ticks. The physical initial packet is $d_0$. Every algebraic operation below is over the binary field. The valid bond functional is
$$
 W_{s,x}(z)=d_s(x+1)(P_s z)(x)+d_s(x)(P_s z)(x+1).
$$
It vanishes on $d_0$ because $P_s d_0=d_s$. A trial supported at or west of $q$ stays at or west of $q+s$, and its value at $q+s$ equals $z(q)$. Only one fastest path reaches that site and its coefficient is one by left-permutivity. [Definition and physical identity](../rule30-015/Cuts.lean)

For each $q=-B,\ldots,B-1$, apply ray separation at $r=q+1$ and choose a time $s_q\le H$ with $d_{s_q}(q+1+s_q)=1$. At the bond immediately behind this site, every trial supported at or west of $q$ satisfies
$$
 W_{s_q,q+s_q}(z)=z(q).
$$
Thus this row has leading coefficient one at $q$ and zero coefficients everywhere west of $q$. The same row works for every trial. These $2B$ rows form a triangular matrix on the first $2B$ coordinates, so they are independent. All bond rows annihilate $d_0$, whose eastern bit is one. Their rank on $2B+1$ coordinates is therefore exactly $2B$.

Equivalently, subtract $z(B)d_0$ from a trial satisfying all bond checks. The residual has eastern bit zero. Descending from east to west, each pivot forces the next residual bit to zero. Lean proves this kernel classification directly. It also proves the pivot for arbitrary supported trials, from which the finite rank statement follows by ordinary elimination. No assumption of center silence enters either proof.

## What is left for the center

The bonds span precisely the linear functionals vanishing on $d_0$. In particular they can express the sum of the two boundary coordinates, both equal to one on $d_0$. For a center row $O_s$, if $O_s(d_0)=1$, then $e_{-B}+O_s$ lies in the bond span. Back substitution with the pivots expresses $e_{-B}$ using that observation and finitely many bonds. If every $O_s(d_0)=0$, adjoining all center observations leaves the same kernel. A bond sampled anywhere in spacetime is a valid physical equation. Interpreting an eastern bond itself as a center reading requires a separate visibility argument.

In the prize reduction $A=2^i+1$ and $B=2^j+1$. Every admissible gap is covered by the kernel theorem. For a proposed temporal period $P=2^a m$ with $m$ odd, choose $i\ge a$ past the transient in age and take $j-i$ a multiple of the multiplicative order of $2$ modulo $m$ with $m=1$ imposing no restriction. Then $P\mid B-A$ and eventual periodicity makes every center comparison zero. The missing step is to force an ordinary center row outside the bond span for at least one admissible pair beyond each onset in each required progression. The simultaneous zero equations are algebraically consistent with the guaranteed boundary bits as long as the actual packet remains center-silent.

There is a concrete phase obstruction to transporting the ray proof to the center. At the constructed ray position $p=C-n+k$, the older sample is $R_n(C+k)=R_n(k)$. The center sample on that same diagonal is $R_n(n)$. If the least diagonal period is $L_n$, the clock identifies these two phases when $k$ is congruent to $n$ modulo $L_n$. In the interior-ray construction $0\le k\le\lceil h/2\rceil<n$. Whenever $L_n>n$, this entire witness window misses the center phase. The official result `center_black_lt` guarantees $L_n>n$ on every diagonal whose center sample is black. Equality of values at other phases can occur, but periodicity of the diagonal alone supplies no such equality. [Official clock theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean)

## Adversarial control and attribution

For the singleton of **Rule 150**, take the same admissible ages 3 and 9. Every one of the 19 packet rays sees a mismatch by relative tick 2, yet the center comparison is zero for every tick. Reflection makes the two neighbors equal in every row, so the center keeps its initial one. Lean checks the ray witnesses and proves the infinite center statement by induction. This refutes the inference from a mismatch on every moving ray to a mismatch at the center. Rule 150 has no quadratic term. Its formal control here concerns the geometry of the readout. The historical Rule 102, eastern cancellation, silent trial, and delayed-pulse controls were rerun. Fixed-endpoint stabilization and the failed four-tick simplification are recorded in [RULE30-010](../rule30-010/README.md) and [RULE30-011](../rule30-011/README.md). [Control transcript](evidence/controls.log)

The official kit provides the right-diagonal recurrence and its dyadic periods, plus the divided-difference construction. Its common-gauge study establishes exterior rigidity beyond the younger right edge for every canonical age pair. The result here covers the full original packet including the overlap and the western edge for age gaps at least two. David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived and formalized this study. [Official common-gauge study](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30CommonGauge.lean)

Run `bash replay.sh /path/to/Rule30PrizeKit` from this directory. The script accepts the immutable lineage kit revision and the official HEAD checked for this study. It builds the imported prerequisites, verifies their fingerprints, checks the partial headlines, runs standalone kernel replay, and audits every local declaration transitively. Two separate checkouts reproduced the lineage result on the same host. The current official checkout was also checked. The prize theorem remains unproved in this study. [Verification records](evidence/) · [Source fingerprints](SHA256SUMS)
