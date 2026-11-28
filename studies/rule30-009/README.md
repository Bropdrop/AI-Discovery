# RULE30-009 — A two-tick gate and an explicit boundary clock

**Wolfram Prize Problem 1 remains open.** We reduce the parity of each RULE30-008 source interval to observations on two width-four strips of the actual singleton spacetime. We prove how much of the strips agrees before any comparison is made. The unproved step is to force unequal total parities on the remaining portions for every required exponent onset and period. [Consolidated research dossier](DOSSIER.md) · [Lean source](Parity.lean)

## Simplifying the nonlinear update

Write five consecutive cells at a single age as $l,a,b,c,d$. Rule 30 is $F(l,a,b)=l\mathbin{\oplus}(a\lor b)$. Iterating twice gives
$$
F(F(l,a,b),F(a,b,c),F(b,c,d))
=l\mathbin{\oplus}G(a,b,c,d),\qquad
G(a,b,c,d)=[a=b]\,(c\lor d).
$$
Thus a bit carried two sites to the right in two ticks flips precisely when the next pair matches and the pair after it contains a black cell. If the first pair disagrees, both possible incoming values of the second pair have the same effect. The proof checks the five Boolean inputs. The product and OR here come from the actual Rule 30 interaction $u_xu_{x+1}$ in its field expansion.

The square identifies the original rule among all quiescent binary radius-one left-permutive rules. Write such a rule as $l\oplus f(a,b)$, with $f(0,0)=0$. On input 00001 the gate demands $f(0,f(0,1))=1$, hence $f(0,1)=1$. On 00010 it demands $f(1,f(1,0))=1$. Therefore $f(1,0)=f(1,1)=1$. This is exactly OR. Both Rule 102 and Rule 150 fail the stencil on 00100, a genuine row of the singleton at time zero. Their singleton centers remain black under the two controls studied previously. The earlier Rule 102 boundary counterexample and Rule 150 rank control remain in the dossier.

## A finite onset for the short left-diagonal period

Write $D_j(t)=u_t(j-t)$ for the cell $j$ sites in from the expanding west edge. The official kit proves that $D_j$ eventually has period $2^{\lceil j/6\rceil}$. The kit also gives a period $2^j$ with onset $2^j-1$. Here we put an explicit onset on the **short** common period,
$$
j\le6u,\quad t\ge12(2^u-1)
\quad\Longrightarrow\quad D_j(t+2^u)=D_j(t).
$$
Individual diagonals may settle sooner or have smaller least periods. [Official eventual-period theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30LeftAntiPeriod.lean) · [Official finite-diagonal onset](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30FiniteDiagonals.lean)

For the proof, a one-bit state driven by a $P$-periodic sequence of transition functions from $T$ repeats with period $2P$ from $T+P$, by the kit’s two-state transducer theorem. If its output is also known to have eventual period $P$, it already has period $P$ from $T+P$. To see this, shift the two readings at $t$ and $t+P$ forward by the same sufficiently large multiple of $2P$, use the eventual short period there, and shift both back using the known $2P$ equalities. This argument does not require reversing a Rule 30 update.

Each new left diagonal is driven by its two predecessors. Start with period one at depth zero. To extend the settled band from $6u$ to $6u+6$, double its clock to $P=2^{u+1}$. Each of the six new coordinates has eventual period dividing $P$ by the kit theorem. The transducer argument incurs at most $P$ ticks per coordinate. The base diagonal at depth one is black from age one. Summing the onset increments gives $6(2+4+\cdots+2^u)=12(2^u-1)$. This bound holds without assuming anything about the center's future. [Proof of the settling bound](Parity.lean)

## Two strips and their common prefix

Use the original exponent conventions $8\le I\le J$, $h>0$, $B=J+2h$. The two center ages are
$$A=18+2^I+2^J=4m+2,\qquad A'=18+2^I+2^B=4m'+2.$$
For the ray ending at age $4m+2$, let $t_k=2m+2+2k$ and $z_k=2+4k$. Sample $D_{z_k}(t_k)$. Its next sample, at $k+1$, differs by the gate on the four cells of depths $z_k+1$ through $z_k+4$ at age $t_k$. At $k=m$ the sample is the center. The second ray uses the same depths with $m'$ in place of $m$.

Take
$$r=\left\lfloor\frac{6(J-5)-2}{4}\right\rfloor.$$
The two ages at matched depths differ by $2^{B-1}-2^{J-1}$, divisible by $2^{J-5}$. Both starting ages exceed $12(2^{J-5}-1)$ since the smaller is at least $2^{J-1}$. Through sample $r$, the depth is at most $6(J-5)$. The settling theorem therefore identifies the samples. Taking consecutive differences identifies **every gate** at $0\le k<r$. This bound grows in every exponent residue class. It rules out using any fixed number of initial gates to separate arbitrarily late comparisons.

Let $P$ and $P'$ be the parities of the gates left at $r\le k<m$ and $r\le k<m'$. The exact source-shell result is
$$W_{IJh}=[I=J]\mathbin{\oplus}P\mathbin{\oplus}P'.$$
Indeed, telescoping from the common sample at $r$ gives $c(A)\oplus c(A')=P\oplus P'$. RULE30-007's dyadic evolution and singleton boundary bits give the future matrix entry $[I=J]\oplus c(A)\oplus c(A')$. RULE30-008's late-cone identity makes that entry the actual adjacent-black-pair source parity $W_{IJh}$. Only two disjoint four-cell strips need to be read from the spacetime. Computing those cells from the original seed can still require interior evolution. The reduction does not give independent choices for the gates.

The Lean source uses $i=I-2$, $j=J-2$ so that $m=4+2^i+2^j$ without natural-number division. The theorem `problem1_of_strip_mismatch` composes the result with the exact official prize statement. For every proposed $M,d>0$ (also allowing $M=0$), it suffices to find $8\le I\le J$, $M\le I$, $d\mid J-I$, and unequal remaining strip parities with $B=J+2d$. This is a sufficient condition with an unresolved premise.

## Adversarial checks and limit of the result

The independent program evolves both the complete singleton row and the adjacent-black source cone, then compares the cone answer with the two-strip calculation. It uses two previously preserved comparisons. [Program](controls.py) · [Readings](evidence/controls.json)

| $I,J,B$ | Gates removed per ray | Remaining parities | Actual shell parity |
|---|---:|---|---:|
| 8, 8, 10 | 4 | 1 and 0 | 0 |
| 10, 10, 12 | 7 | 1 and 1 | 1 |

In the second comparison the gates at index 324 have different values, yet the two remaining parities agree. Lean checks the local mismatch against the kit's exact integer-row evaluator and the cancellation against the preserved even-gap theorem. Thus even a genuine gate mismatch past the settled band need not produce a singularity. The odd-gap counterexample from 008 still applies to the late-cone identity. The paired-interval, fixed-budget and earlier source-layer counterexamples remain intact.

The open issue concerns the remaining total parity. A proposed exponent class can satisfy the required shell pattern if its complete post-cut strip parities always agree. Neither the local gate, the explicit settling time, nor the observed local disagreements force an odd total difference in every required class. There is no qualified prize submission.

## Alternative calculation and rejected inferences

We also examined the oriented run-start observable from RULE30-002. Put $Av(x)=v(x-1)+v(x)$ and $J(v)(x)=(1+v(x))v(x+1)$. Then the true update is $Av+J(v)$. Write $J_n(t,x)$ for the contribution of successive run starts propagated by $A$, with zero initial contribution. Direct induction gives $U_{t+n}=A^nU_t+J_n(t)$. For $t=2^I+18$, $q=2^J$, $p=2^B$ with $B\ge J+2$, the two center readings differ by $J_q(t,-q)+J_{p-q}(t+q,0)$. To check this, expand $A^{p-q}$ as the sum of left shifts by $0,q,2q,\ldots,p-q$ using the binary repunit. At age $s=t+q$ only shifts $0,q,2q$ can contribute. The preserved edge bits give $U_s(-2q)=[I=J]$, and expanding $A^q$ gives $U_s(-q)=[I=J]+J_q(t,-q)$. The two known bits cancel. This pencil-and-paper alternative still needs a comparison of two spatially distributed run-start sums. We selected the width-four strip identity for formal verification.

A longer common prefix in the two archived finite examples supplies no uniform bound beyond the proved clock argument. The indefinite continuation of an observed finite gate sequence and the inference from an odd number of cones to odd parity of their sum both lack justification. No numerical bound on a proposed period or transient was introduced.

## Sources and replay

David Boyd (Bropdrop / The Wolfpack) directed the research. OpenAI Codex developed the new arguments, implementation and reproducibility evidence. The Hanna/A368635 analogy motivated looking for a simpler characteristic-two update. The proof starts from Rule 30 itself and uses no assertion about the A368635 sequence. The six-depth eventual period and the Boolean transducer lemma come from the official kit. The contributions here are the explicit onset derived from them and the quantified common-prefix reduction for the source shells. Historical review establishes antecedents without claiming priority for the local Boolean identity. [Official kit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/5fb591588cfa869bfdc47946799b5ddd70a903d1) · [Rowland on local nested structure](https://www.complex-systems.com/abstracts/v16_i03_a04/) · [Registry and environment review](evidence/sources.json)

From this directory, with its sibling studies and the pinned kit built, run `sha256sum -c SHA256SUMS`, then `bash replay.sh /path/to/Rule30PrizeKit`. The script checks both inherited source hashes and the Lean and Mathlib pins, assembles one official-checker module, runs the partial-claim checker, standalone kernel replay and transitive audit, and reproduces the causal controls and local dependency map. The two checkouts share a machine and compiler. [Primary](evidence/replay-primary.log) · [Second checkout](evidence/replay-independent.log) · [Full assembled dependency graph](evidence/dependencies-009.json)
