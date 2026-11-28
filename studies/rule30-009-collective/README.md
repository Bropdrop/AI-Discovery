# One discrepancy packet for an entire dyadic residual sequence

David Boyd (Bropdrop) directed this investigation. OpenAI Codex developed the arguments, Lean proofs, checks and preservation records. All additions concern the actual singleton unless a control or an algebraic statement explicitly names a wider domain. The universal parity violation remains open.

## The sequence and its exact change of scale

Let $A_n(m)$ denote the bit on source ray $n$ at its $m$-th observation. For $m\le n$ define the residual and overlap bits by

$$r(m,n)=A_n(m)+A_n(n),\qquad o(m,n)=A_m(m)+A_n(m).$$

Their sum is the difference of the two actual center endpoints. For the right-diagonal lag field $J_h^q(t)=R_h(t)+R_h(t+q)$, put $H=4n+2$ and $q=2(n-m)$. Then $r(m,n)=J_H^q(H-q)$. Consecutive choices of exponents change **both** $q$ and $H$. A lag-doubling identity at one fixed site would omit the motion of the observation.

Consider three increasing ray lengths $m,n,p$ with $p-n=\lambda(n-m)$. Write $H'=4p+2$, $s=H'-H$, $t=H-q$, $w=H'-\lambda q$. Work over the binary field. The exact recurrence is

$$
r(n,p)=r(m,n)
 +\sum_{a=0}^{\lambda-2} J_{H'}^q(w+aq)
 +\sum_{v=0}^{s-1} K_{H+v}^q(t+v),
$$

where an empty sum is zero and

$$
K_h^q(t)=J_{h+1}^q(t)
 +R_{h-1}(t)J_h^q(t)
 +(1+R_h(t+q))J_{h-1}^q(t).
$$

The first sum consists of all the earlier short-lag blocks. The second transports the final block from its old to its new observation. To derive it, telescope $J^{q+r}(t)=J^q(t)+J^r(t+q)$ at fixed depth. The remaining block differs from the old one by the sum of the single-step differences $J_{h+1}^q(t+1)+J_h^q(t)$. Substitution of the Rule 30 OR update gives exactly $K$. Both sums use the *old* lag. At exponent spacing $e$ one has $\lambda=2^e$, including $e=2d$ in the even-gap prize comparison. [Scale transfer and specialization](Collective.lean)

For the singleton triangle with fixed first exponent $I=8$ and references $8,10,12$, the old residual is one, the earlier-block sum is zero, the transport correction is one and the new residual is zero. In particular, omitting the correction gives a wrong prediction on an admissible comparison. The independent check evolves the original right-depth packed rows and computes the correction from the local nonlinear expression at each intervening tick. [Exact readings](evidence/controls.json) · [Independent calculation](controls.py)

## A fixed finite input for every scale

Use the exponent coordinates in the Lean sources, where the original exponents are shifted down by two. For fixed $i,b,e$, let $m_r=4+2^i+2^{b+r}$ and $n_r=4+2^i+2^{b+r+e}$. Let $q=2(n_0-m_0)>0$. The lag of the $r$-th comparison is exactly $2^r q$. For any $u\ge1$ with $2^u\mid q$, the packet from the preceding study is the single fixed vector $b_a=J_a^q(0)$ for $u<a\le 2q$. Its last bit is one. The transfer coefficient $W_a(t,h)$ is the response to a unit at depth $a$ with the coefficients evaluated along the actual two histories at lag $q$.

For *every* shift $r$, put $h=4n_r+2$ and $t=2n_r+2+2m_r$. Then

$$
r(m_r,n_r)=\sum_{u<a\le2q}
 \left(\sum_{j=0}^{2^r-1}W_a(t+jq,h)\right)b_a .
$$

The inner sum is the observation mask at scale $r$. Split the long lag into $2^r$ short ones, apply the preceding packet identity to each block and exchange two finite sums. Neither the packet nor the base-lag transport rule changes. Its observation masks can vary indefinitely. A fixed-dimensional input alone places no bound on the temporal complexity of arbitrary changing masks.

XOR any finite collection of masks before reading the packet. In particular, if its combined mask is one at $2q$ and zero on the rest of the interval, the combined residual parity must be one. An even overlap parity on those same comparisons would then force a distinguishing center pair. A combined zero mask with odd overlap would work as well. These are sufficient certificates. The proofs produce no such family beyond every onset and period. [Common-packet and certificate theorems](Collective.lean)

## What three and four comparisons eliminate

A triangle has the exact residual defect

$$
r(m,n)+r(n,p)+r(m,p)=
 [A_n(m)+A_p(m)]+[A_n(n)+A_p(n)].
$$

Thus the unknown terminal bit of the longest ray cancels. The four remaining readings are its two comparisons with the middle ray at opposite ends of the common segment. On lengths $132,324,1092$ the individual residuals on edges $(m,n),(n,p),(m,p)$ are $1,0,1$. The triangle sum vanishes. On singleton ray lengths $0,516,1284$ the sum is one. The latter tests the general moving-frame assertion only. Length zero is outside the prize exponent family. Additional targeted triangles on the stated exponent progressions and their exact domains are recorded in the controls. Their finite sample does not classify all admissible triangles.

There is an unconditional four-comparison law *inside* admissible progressions. Fix any finite collection of shorter ray lengths at most $K$, and let two longer references have dyadic indices $b\le c$ in the shifted convention. Put $u=\lceil(2+4K)/6\rceil$. It suffices that $b\ge u+3$. Write $n_b=4+2^i+2^b$. For any two shorter lengths $m,m'\le K$,

$$
r(m,n_b)+r(m,n_c)=r(m',n_b)+r(m',n_c)
                     = A_{n_b}(n_b)+A_{n_c}(n_c).
$$

Indeed, the bridge reading at $m$ is on the fixed left diagonal of depth $2+4m$. The common clock $2^u$ has settled by the age $10(2^u-1)$. The two bridge ages differ by a multiple of $2^u$. Their values agree before the terminal bits enter the calculation. This argument applies to all $m\le K$ simultaneously. It respects any further restrictions on the exponent residue class. After this threshold every column of the rectangular residual array equals one fixed column or its bitwise complement.

This identity eliminates all four residual bits in a closed rectangle. It is also invariant under adding an arbitrary bit depending only on the longer reference. Consequently it cannot distinguish any proposed labeling of the terminal center bits. Similarly, on any closed chain the *full* overlap-plus-residual discrepancies telescope to zero at the endpoints even without Rule 30. These are exact limitations on what can be deduced by cancellation alone.

## Remaining implication for the prize

For every onset $M$ and positive period parameter $d$, it suffices to produce a finite collection of actual aligned comparisons past $M$ with unequal total overlap and residual parities. At least one selected pair then differs. The formal theorem composes that implication through the prior strip, shell, singularity and dyadic-discrepancy results into the official `Rule30Prize.Problem1`. The missing input is a construction of those collections for **every** $M,d$. The fixed-packet formula provides the coefficients and a possible witness test. The known packet-edge bit and automatically vanishing rectangles do not force the required mismatch. The current checker claim is partial. [Conditional implication and controls](Collective.lean) · [Earlier dependency chain](DOSSIER.md)

## Attribution and replay

Jen's diagonal periodicity results and subsequent work on local nested structure precede this study. Wolfram's 2002 notes explicitly describe period doubling at a white stripe with an odd number of black cells in the preceding cycle. The kit formalizes reset, accumulation, twin periods and inhibition among its existing results. The earlier stage here quantified onset costs and returned discrepancies. The formulas above specialize ordinary addition of lag differences, finite-sum linearity and the exact two-history Rule 30 update to the source-ray geometry. The sources reviewed establish historical context. They do not certify priority for these refinements. [Wolfram, page 871](https://www.wolframscience.com/nks/notes-2-1--rule-30/) · [Rowland, Local Nested Structure in Rule 30](https://content.wolfram.com/sites/13/2018/02/16-3-4.pdf) · [Official historical catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/equivalents/CATALOG.md) · [Public contribution registry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions)

Run `bash studies/rule30-009-collective/replay.sh /path/to/Rule30PrizeKit` from the ZIP or source checkout with the kit pinned at `5fb591588cfa869bfdc47946799b5ddd70a903d1` and a working Lean 4.35.0 toolchain. The script checks the preceding full assembly digest, compiles the cumulative submission, runs the official partial checker and standalone kernel checker, audits all transitive axioms, regenerates the proof-dependency graph, and independently reproduces the finite readings. The two recorded local checkouts ran on the same host. [Primary transcript](evidence/replay-primary.log) · [Separate replay](evidence/replay-independent.log) · [Verification metadata](evidence/provenance.json)
