# RULE30-007 — Dyadic discrepancies and the nonlinear sources of Rule 30

**The singleton center problem remains open.** On any selected finite set of dyadic scales, each dimension missing from the future-source matrix forces an additional distinct center discrepancy stream. We prove this bound for the actual singleton evolution. Whether the future sources have unbounded rank deficits remains unresolved.

The full singleton row supplies an infinite triangular family of spatial witnesses, one for each dyadic lag from 256 onward. Each witness distinguishes its scale from every larger scale before the contributions of later adjacent-black pairs are added. We give an exact survival test using those later contributions. On the actual spacetime, both survival and cancellation occur at the very first witness row. [Lean source](Rule30Submission.lean)

Write $u(t,x)$ for the singleton evolution, $c(t)=u(t,0)$, and $F_m(t)=c(t+2^m)+c(t)$. Every sum in this study is in $\mathbf F_2$. Our $F_m$ is the requested dyadic discrepancy stream. The kit uses the letter $D$ for a moving left-edge diagonal.

## A full-history witness at every scale

Put $q=2^m$, $m\ge8$, and use the actual row at age $a_m=q+18$. Its cells at $-q,+q$ are exactly **1,0**. For every $n>m$ both cells at $-2^n,+2^n$ are white. Consequently the matrix
$$
S_{mn}=u(a_m,-2^n)+u(a_m,2^n)
$$
has ones on the diagonal and zeros strictly to its right. Every initial square of this infinite matrix is nonsingular. The rows here are genuine singleton rows, including their entire evolution up to the stated ages. The matrix records the spatial part of the dyadic center update.

**Proof.** The outer 19 cells at each edge evolve autonomously in coordinates moving with that edge. At ages 274 and 530 the two 19-bit strips agree with their respective earlier values. Packed in increasing spatial order, their values are 342547 on the west and 315254 on the east. The pinned kit's exact integer-row theorem and kernel reduction check those four integers. The local rule then propagates strip equality for all future times, on both edges simultaneously. At age 274 the depth-18 west bit is 1 and the depth-18 east bit is 0. Every age $2^m+18$ for $m\ge8$ belongs to that same phase modulo 256. For $n>m$ the proposed probes lie outside the light cone because $2^n>2^m+18$. This is a finite initialization of an infinite induction. [Formal statements](Rule30Submission.lean) · [Independent strip calculation](controls.py)

Define the linear Rule 150 operator $Lr(x)=r(x-1)+r(x)+r(x+1)$ and the actual bond source $B_t(x)=u(t,x)u(t,x+1)$. Define
$$
K_0(t)=0,\qquad K_{j+1}(t)=L K_j(t)+B_{t+j}.
$$
The Boolean update gives $u(t+j)=L^ju(t)+K_j(t)$. Squaring in characteristic two gives $L^{2^m}r(x)=r(x-2^m)+r(x)+r(x+2^m)$. Thus the **exact** full discrepancy at row $a_m$ is $F_n(a_m)=S_{mn}+K_{2^n}(a_m,0)$. For every $n>m$,
$$
 F_m(a_m)\ne F_n(a_m)\quad\Longleftrightarrow\quad
 K_{2^m}(a_m,0)=K_{2^n}(a_m,0).
$$
The right side uses only adjacent-black source events at or after the witness row, propagated with their exact spatial weights.

At $a_8=274$, the readings $c(274),c(530),c(786),c(1298)$ are $0,0,0,1$. Consequently lag 256 and lag 512 agree at this pivot, while lag 256 and lag 1024 differ there. The kit's verified center bits and our checker replay certify both outcomes. The claim that every spatial pivot survives is therefore false. [Proof and control](Rule30Submission.lean)

## Distinguishing streams suffices for every period

A collision $F_m=F_n$, $m<n$, is exactly equality of two center shifts. It gives a tail beginning at $2^m$ with period $2^n-2^m$. Equality only after an age $T$ gives the same period beginning at $T+2^m$. Conversely an eventually periodic center has finitely many shifts and hence finitely many dyadic discrepancies. An aperiodic center makes **every pair** different arbitrarily late. This proves the exact equivalence with infinitely many distinct streams. It does not require independence.

There is a source-only test for a collision. Let $q=2^m$, $k>0$, $h=2^k-1$. In $F_{m+k}(t)+F_m(t)$, one common $q$-step block cancels. What remains is the parity of the $h$ values $F_m(t+iq)$, $1\le i\le h$. Each can be computed entirely from actual nonlinear bonds. Indeed the homogeneous Rule 150 evolution of the initial singleton is mirror symmetric, so
$$
 F_m(t)=K_t(0,-q)+K_t(0,q)+K_q(t,0).
$$
If the two streams coincide from $T$, then on **every residue class modulo $q$**, after $T+q$, every sliding $h$-block of this pure source signal has even weight. Subtract successive blocks. The entering and leaving bits agree, so the corresponding phase sequence repeats with the odd period $h$. An odd count on even one of the specified strips separates the two streams.

More generally, summing $h$ consecutive $q$-blocks starting at $t$ gives $c(t+hq)+c(t)$ for every positive integer $h$. If a candidate period $P$ divides $hq$, its whole stacked sum vanishes after the claimed transient. Individual nonzero terms can persist. For example, the repeating binary clock with its black bit at residue 0 modulo 3 has nonzero discrepancies at every dyadic lag arbitrarily late. Its adjacent dyadic streams always differ, yet there are exactly two streams and all its Hankel ranks are at most three. [Odd-period control](Rule30Submission.lean)

**One comparison per scale suffices.** Use the pair of exponents $m,m+m!$. Under any eventual period, some earlier exponent pair collides, and doubling both time shifts preserves equality. The sequence indexed by exponent is therefore eventually periodic with some exponent-period $d$. For all sufficiently large $m$, $d$ divides $m!$, so these particular pairs coincide at every tick. Conversely nonperiodicity separates every such pair arbitrarily late. Thus an odd source count on one of the corresponding repunit strips for arbitrarily large $m$ and arbitrarily late observation suffices. This treats arbitrary odd factors and arbitrary transients. The comparison is an existence argument and makes no efficiency claim for factorial-sized lags.

In particular, the following is a **sufficient unresolved spatial statement**. At arbitrarily large $m$, the two future cone parities $K_{2^m}(a_m,0)$ and $K_{2^{m+m!}}(a_m,0)$ coincide. The pivot theorem would turn each equality into a genuine stream separation. Establishing that restricted equality for every pair is unnecessary. The actual age-274 example also explains why one cannot simply discard the future sources.

## What simultaneous erasure costs

Choose **any** exponents $8\le e_0<\cdots<e_{N-1}<b$. Use pivot times $t_i=2^{e_i}+18$. Form two binary matrices
$$
 A_{ij}=F_{e_j}(t_i)+F_b(t_i),\qquad
 Q_{ij}=K_{2^{e_j}}(t_i,0)+K_{2^b}(t_i,0).
$$
$A$ reads true center differences. $Q$ compares the parities of the future adjacent-black-pair contributions. The reference exponent $b$ is above every pivot, so both spatial probes of the reference are outside the corresponding light cone. The exact evolution gives $A+Q=S$ restricted to the selected scales. This $S$ is unit lower triangular even when the exponents have arbitrarily large gaps.

Rank subadditivity now gives $N\le \operatorname{rank} A+\operatorname{rank} Q$. Every selected complete stream equal to the reference contributes a zero column to $A$. Equal complete streams contribute identical columns. Thus if $Q$ has nullity $r$, at least $r$ distinct complete selected streams differ from the reference. Unbounded nullity on any family of finite selections would prove the prize theorem. Conversely if all selected streams equal the reference then $Q=S$ entry by entry and must have rank $N$. This is a constraint on the actual correlations among future sources across scales, beyond the test of a single pivot. Full future rank can also coexist with surviving center differences, as the three-scale examples in the receipts illustrate.

There is a second sufficient condition requiring only a *single* singular matrix for each candidate onset $M$ and positive exponent period $d$. Choose the exponents and the reference at or after $M$, all congruent modulo $d$. A collision of two complete streams propagates under doubling to a period in the exponent index. All the selected center columns would then vanish relative to the reference for that period. Singularity of $Q$ would contradict full rank. No source theorem forcing these singularities for arbitrary $M,d$, or forcing unbounded nullity, has been established.

**Counterexample to immediate compensation.** In the actual singleton history the pairs $(10,11),(10,12),(11,12)$ all agree at the smaller exponent’s pivot, as does $(12,13)$. These are equalities at those particular times. The finite controls also give the one-by-one zero future matrix for exponent 8 with reference 10, where a pivot survives. None of these finite observations decides what happens on an infinite subsequence. [Formal statements and kernel-checked comparisons](Rule30Submission.lean) · [Reproducible finite matrices](evidence/controls.json)

## A nonlinear layer with infinitely many witnesses, and genuine cancellation

The first nonempty bond row, $B_1$, consists of the two sources at $-1,0$. Put $E(t)=(L^t B_1)(0)$, measured relative to absolute age two. For every $m,k\ge0$, at $t+1=2^m(4k+1)$ its lag-$2^m$ discrepancy is 1 and every larger dyadic discrepancy is 0. Thus this **individual genuine source layer evaluated at the center** already has infinitely many independent discrepancy streams. Choosing one such time for each $m$ gives triangular witnesses of unrestricted order.

For the proof, let $g(t)$ be the neighbor of the center of the Rule 150 singleton. Its center is always 1. Linearity and translation give $E(t)=1+g(t)$. Frobenius scaling gives $g(2s)=0$ and $g(2s+1)=1+g(s)$, hence $g(t)=v_2(t+1)\bmod 2$. The prescribed lag $2^m$ changes this valuation from $m$ to $m+1$. Any larger lag preserves it. Wolfram previously documented the neighboring Rule 150 sequence. Here it computes the contribution of a specified Rule 30 source and provides simultaneous witnesses. [Wolfram, *A New Kind of Science*, Rule 150 note](https://www.wolframscience.com/nks/notes-3-2--rule-150/)

The very next source row, $B_2$, consists of a single site at $-2$. At absolute age $3+2k$ its contribution is the Rule 150 value at time $2k$, position 2, namely $g(k)$. The first source contributes $E(2k+1)=g(k)$ at exactly that age. They cancel for **every** $k$. In particular all of the first layer's displayed witness comparisons for $m\ge1$ use odd absolute ages and are erased by these first two layers combined. The actual later sources can change the result again. Thus the nonperiodicity of an isolated genuine nonlinear layer does not prove nonperiodicity of their sum. [Formal layer decomposition and cancellation](Rule30Submission.lean)

## Hankel rank, rationality and finite nonlinear certificates

For any binary sequence, bounded ranks of all finite Hankel submatrices, a rational generating series over $\mathbf F_2$, a linear feedback recurrence from zero with possibly singular feedback, and eventual periodicity are equivalent. Every finite row/column selection embeds in a leading square. Bounded square ranks yield a common nonzero relation among shifts. A recurrence has finitely many binary states. A tail with transient $T$ and period $P$ has a generating series with denominator $1+X^P$ after the finite initial polynomial is included. The kit proves the stronger Kronecker determinant criterion that infinitely many nonsingular leading squares also suffice. This study imports those results and checks the arbitrary-rectangle and invertible-denominator statements. [Official linear-relations module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/equivalents/Rule30Equivalents/LinearRelations.lean) · [Generating-series module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/equivalents/Rule30Equivalents/PowerSeriesF2.lean)

For a dyadic lag $q$, form all $(q+1)$-bit windows of the pure bond signal $F_m$. Test if their binary linear span contains the all-ones vector. A positive answer uses finitely many offsets, which need not be consecutive. Sum the corresponding translates of the center into a sequence $s$. Its $q$-th forward difference is 1 for $q+1$ ticks because $(1+S)^q=1+S^q$ for the temporal shift $S$. Row and column differencing transform its Hankel block into a matrix with an antidiagonal of ones and zeros beyond it. This forces rank $q+1$ in a finite rectangle of the **unfiltered** center Hankel matrix. A repunit filter is a useful special case. Two identical $q$-tick flux windows with odd intervening flux parity yield the required flat difference layer.

There is a sharp converse bound. If the span fails the test over **all** starting ages, duality gives a polynomial $B$ of degree at most $q$ with $B(1)=1$ which annihilates the flux. Hence $B(S)(1+S^q)$ annihilates the center from time zero. Every finite center Hankel rectangle has rank at most $2q$. This bound is attained among binary sequences. Take a sequence vanishing up to its first 1 at $2q-1$, then repeating that 1 every $q$ ticks. Every lag-$q$ window has last discrepancy coordinate zero, whereas its leading Hankel matrix of order $2q$ is anti-triangular with antidiagonal ones. Failure to find a certificate in a finite search does not establish failure of the infinite-span test. For stacks with arbitrary multiplier $h>0$ after any age $T$, an unsuccessful infinite-span test bounds every rank in the corresponding tail by $(h+1)q$.

**Further controls.** The kit's antiperiodic Rule 30 moving diagonals give a full-rank block of order $2^m+1$ at every sufficiently late phase for a suitable diagonal, for every $m$. At that diagonal the scale-$2^m$ flux is 1 and the scale-$2^{m+1}$ flux is 0 after settling. Automatic upward lifting fails even inside a genuine Rule 30 spacetime. The symmetric singleton under Rule 150 likewise has full dyadic moving-diagonal blocks of every such order, from every phase, while its center stays black and has rank one. These controls distinguish moving-edge rank, individual-source rank and actual center rank.

The accompanying Python program computes bond parities independently of center shifts, performs binary elimination, returns explicit nonsingular minors and runs Berlekamp–Massey on just 113 readings. For example the seven source offsets $0,1,2,3,5,6,11$ sum to the all-ones vector of length 17 at $q=16$. The leading $8\times8$ center matrix has rank 7, refuting an induction that assumes every leading dyadic matrix is nonsingular. These numerical receipts illustrate the universal lemmas. A pre-existing verified registry contribution proves that any center recurrence must satisfy transient plus order at least 65,537. We have not raised that record. [Computational receipts](evidence/controls.json) · [Historical review](evidence/sources.json)

## Preservation and replay

David Boyd (Bropdrop / The Wolfpack) directed the research. OpenAI Codex developed the present arguments, code, formal replay and preservation records. The study surveyed the official registry, the kit, Massey's shift-register synthesis, the additive-automaton polynomial literature, Rowland's Rule 30 diagonal work and Wolfram's Rule 150 calculation. We make no claim of historical priority. Earlier Bropdrop work supplies the forward rationality criterion, inverse-series distinctions and spatial parity identities. The repunit used here has a different role as an exact sum of translated nonlinear cones. The scalar parity of earlier spatial observables does not specify the position-dependent weights of those cones. [Massey](https://crypto.stanford.edu/~mironov/cs359/massey.pdf) · [Martin, Odlyzko and Wolfram](https://www-users.cse.umn.edu/~odlyzko/doc/arch/cellular.automata.pdf) · [Rowland](https://www.complex-systems.com/abstracts/v16_i03_a04/)

From this study directory, run the following with Git, elan, Python 3 and GNU shell utilities. The official kit requires the pinned Mathlib dependencies. The two replays used separate kit checkouts on one machine with the same Lean toolchain. The checker claim is partial.

```sh
sha256sum -c SHA256SUMS
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git /tmp/rule30-007-kit
git -C /tmp/rule30-007-kit checkout --detach 5fb591588cfa869bfdc47946799b5ddd70a903d1
(cd /tmp/rule30-007-kit && lake build Rule30PrizeKit)
./replay.sh /tmp/rule30-007-kit
```

[Primary replay](evidence/replay-primary.log) · [Second checkout](evidence/replay-independent.log) · [Baseline preservation](evidence/baselines.json)
