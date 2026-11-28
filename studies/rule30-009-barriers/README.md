# When can a singleton mask enter the four-site strip?

David Boyd (Bropdrop) directed the investigation. OpenAI Codex developed the arguments and verification. The previous study isolated one predetermined black bit on a pair of scales. Here the question is what prevents that mechanism from repeating at a later observation.

## An exact survival test

Write $W_a(t,h)$ for the transfer from initial right depth $a$ to right depth $h$ at age $t$, for base lag $q$ and discarded right band $h\le u$. A unit moves by zero, one or two depth coordinates per tick. Nothing reaches $h>a+2t$. At $h=a+2t$ there is exactly one possible path. Put $a=2q-(j+1)>u$. This path has fixed west offset $j+1$ relative to the later singleton row. Its coefficient is

$$W_a(t,a+2t)=\prod_{s=0}^{t-1}(1+D_j(q+s)).$$

Indeed, at its next site the zero- and one-depth predecessors lie beyond its speed bound. The two-depth predecessor contributes its old coefficient times $1+R_{a+2t+1}(q+t)=1+D_j(q+t)$. The empty product is one. The coefficient is one precisely when the predecessor diagonal stays white throughout the interval. A single black tick kills this particular path.

In the transpose, a mask supported on west offsets at most $j+1$ and carrying a one at $j+1$ has exactly this coefficient at the corresponding initial offset: taps at smaller offsets are outside its forward cone. The same argument works on any later subinterval with the right band out of reach. Thus a permanently white predecessor protects the leading term for arbitrary duration, independently of all the smaller offsets.

The kit proves $D_7$ white from age seven and supplies eventually white diagonals at unbounded depths. Hence eight is a concrete protected offset. For arbitrarily large offsets there exists an onset after which the same protection holds for every sufficiently wide lag packet. Select any finite increasing list of such predecessors and take one lag past their white onsets, wide enough to contain all selected sites. At every duration the matrix of transfers between these initial and final west offsets has diagonal ones and zeros strictly above it by the speed bound. Its determinant is one. This gives arbitrary-order minors **for unrestricted west-band observations**. [Formal results](Barriers.lean) · [Official white diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30LeftUnbounded.lean)

## Exact eight-to-three test

Suppose a backward mask is already supported at offsets $0,\ldots,8$. Assume $q\ge7$, $2q-8>u$, and at least six pulls remain. The lower four coefficients cannot feed into any of offsets $4,\ldots,8$. Write the five higher coefficients as $(a,c,d,e,f)$. At the pull from age $s+1$ to $s$ set $b=D_3(q+s)$. In this band the early row is white at the relevant older inputs. The kit's exact formulas give $D_4=1$, $D_5=D_6=D_3$, and $D_7=0$ at the later inputs. Substitution in the transpose gives

$$
(a,c,d,e,f)\longmapsto
((1+b)a+c+d,\ d+e,\ (1+b)d+e+f,\ (1+b)e+f,\ f).
$$

The phase $b$ alternates. After six pulls, all five outputs are zero **if and only if $f=0$**. The uniform horizon is sharp over arbitrary masks in this band: for one phase five pulls can leave a nonzero high term even when $f=0$. This sharpness assertion concerns the transfer rule and does not claim that the worst-case mask occurs on an admissible source comparison. Lean checks both Boolean statements for every input. The displayed identification with the cellular update follows from the cited kit formulas. This test explains what to check at entry into the eight-offset band; it leaves the first arrival at that band open. [Exact diagonal formulas and attribution](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30WhiteSpacing.lean)

## Fixed earlier endpoints give a stable *mask*

The following extension is a paper proof. It concerns the full linear functional on candidate packets with the two actual histories held fixed. Fix two earlier ray lengths $m<n$, set $q=2(n-m)$, and vary the common longer reference $p$. The difference of its two suffix masks is a single observation at $h=4p+2$, $t=2p+2+2m$. Its west offset
$$B=2(q+t)-h=2q+4m+2$$
is independent of $p$. This remains true for distant references whose two suffix lengths are not individually multiples of $q$: the common part of the suffix cancels before the one-block lag is taken.

Retain the entire west band $0,\ldots,B$ with zero coefficients outside its west boundary. For sufficiently large $t$ the discarded right band cannot intersect it. All coefficients in its one-step forward transfer are periodic with a common power-of-two period $P$: the newer-row bits are fixed left diagonals at age $q+t$, and the older bits are fixed left diagonals at age $t$ or lie outside the older cone. The prior improved onset applies to the finite set of diagonals involved. Forward transfer is lower triangular in west offsets. Its diagonal at offset zero is one, and at offset $j+1$ it is $1+D_j(q+t)$.

Start at a settled phase and let $A$ be the transfer over a full $P$ ticks. Its diagonal entries are one precisely at offset zero and after the eventually white diagonals among $D_0,\ldots,D_{B-1}$. Choose a power of two $L\ge B+1$. The triangular matrix $A(A+I)$ has zero diagonal, hence its $L$-th power vanishes. Its factors commute. In characteristic two, $(A+I)^L=A^L+I$. Consequently $A^{2L}=A^L$. This proves a period dividing $LP$ for the *whole transfer from the original input* once $LP$ ticks have passed from the settled phase, including intermediate phases by periodicity of the coefficients. For references $p=C+2^b$, sufficiently late reference ages all coincide modulo $LP$. Their full masks for this fixed pair $m,n$ are therefore identical.

The settled full-band transfer $A^L$ is idempotent and its rank equals the number of ones on its diagonal: its image and kernel give a direct sum, and its triangular characteristic polynomial counts the algebraic multiplicities of one and zero. For $B\ge1$ this rank is $1+\mathrm{whiteCount}(B-1)$, at most $1+\lfloor(B+4)/6\rfloor$ by the kit's spacing theorem. Restricting to the actual packet input or an individual output can reduce that rank. This result sharpens the previously established stability of the observed bits: changing any earlier packet coordinate with the masks frozen cannot distinguish sufficiently distant references for a fixed pair. The bound and the stabilized mask both depend on the pair.

## Why these minors do not settle the prize

An actual path from input depth $a$ to the unmatched source observation at $(t,h)=(2p+2+2m,4p+2)$ incurs a compulsory deficit relative to maximal speed. If it makes $n_0,n_1,n_2$ moves of the respective depths, then
$$2n_0+n_1=2t-h+a=4m+2+a.$$
In particular every source path leaves the maximal-speed characteristic. The protected minors directly observe those characteristics, while source entries depend on paths that have left them. There is no deduction of center Hankel rank from these minors.

The remaining problem is to control the coefficients produced by those slower paths as the *earlier* endpoints and exponent residue class change. A universal construction must ensure the appropriate entry support or another parity violation for every onset and period test, together with the overlap parity. Stability at fixed earlier endpoints narrows the useful search but does not give that construction.

## Verification and preservation

Lean checks the speed bound, extreme coefficient equivalence, unbounded protected offsets, determinant, six-pull Boolean test, five-pull limitation and source-path deficit. The fixed-band stabilization and rank argument above is given as a conventional proof and is outside the current Lean headlines. The official claim is partial. Run `bash replay.sh /path/to/pinned/Rule30PrizeKit` from this directory. Two separate pinned checkouts on the same host replay the source, the official checker, standalone kernel and transitive axiom audit. [Primary transcript](evidence/replay-primary.log) · [Separate replay](evidence/replay-independent.log) · [Prior scaling study](../rule30-009-scaling/README.md) · [Consolidated dossier](../rule30-009-collective/DOSSIER.md)
