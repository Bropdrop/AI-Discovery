# RULE30-026 · Parity on width progressions

**Partial result.** A whole class of sufficiently deep eastern layers cancels in blocks of 64 when the width is aligned. For the full source diamond there is a different cancellation, requiring no alignment of layer clocks: the response outside the central forward cone collapses to one known bit and two inner diagonal streams. The missing mathematical result is a discrepancy between those inner boundary terms and the genuine sources inside the cone. The universal prize theorem remains unresolved.

## What is being tested

Use the actual singleton row $u_t(x)$ and the recorded source $Q_t(x)=u_t(x)u_t(x+1)$ over the binary field. $J_d(t,x)$ is the RULE30-025 weighted XOR of these emissions in the causal region $s+|y-x|<d$ at ages $t+s$. For each proposed center period $P$, the preceding study constructed a positive step $K(P)$ divisible by 256. Perpetual agreement after $T$ requires $J_d(18+d,0)=1$ for **every positive multiple of $K(P)$** with $18+d\ge T$. This study starts from commit `2cfcb4e9512f9a6de9e094a0e3727cc9017009f5`. Its checksummed files were verified and its official partial checker, standalone kernel replay, axiom audit and direct controls were run again. [Predecessor theorem](../rule30-025/Obstruction.lean) · [New baseline replay](evidence/baseline.log)

## What doubling preserves

Let $C_d$ be the previous temporal polynomial and $E$ the time shift. Then $C_{2d}=C_d^2$. The exact response at any site and age is
$$
J_{2d}(t,x)=C_d(E)J_d(\cdot,x)(t)+J_d(t,x-d)+J_d(t,x+d).
$$
Writing $S^d$ for spatial translation by $d$ and $L_d=C_d(E)+S^d+S^{-d}$, the responses at widths $2d,4d,8d$ equal $L_d J_d,L_d^3J_d,L_d^7J_d$ respectively. This follows by repeated squaring of commuting shifts. There is also a recurrence between three consecutive multiples of any step. The Lean proofs establish the polynomial identities, the arbitrary-width doubling and the three-width response formula. These response identities hold even for an arbitrary prescribed forcing. In using them at width $2d$ the initial age is $18+2d$, which changes the age for the width-$d$ terms too. No parity sign can be inferred from the doubling law alone. A separate comparison for genuine sources shows that, on sufficiently fine width progressions, any prescribed number of mirrored outer shells agree term by term, and identifies the remaining interior difference. [Polynomial](Polynomial.lean) · [Source response](Scale.lean) · [Consecutive multiples](Stride.lean) · [Width comparisons](Pairing.lean) · [Four and eight widths](Qualified.lean)

## Independent cancellation in the true eastern sources

Write $R_h(t)=u_t(t-h)$ and $D_h(t)=u_t(h-t)$. A right-moving source at depth $h=19+k$ is observed at elapsed time zero at distance $d-1-k$ from the center. For $k+1<d$, its *complete* contribution to $J_d(18+d,0)$ is $A_k(E)S_h(18+d)$, where $S_h(t)=Q_t(t-h)$. Direct application of the source recurrence gives
$$
A_0=A_1=1,\qquad A_{k+2}=A_{k+1}+(1+X)A_k .
$$
In particular $A_{2^n-1}=1$ and $A_{3\cdot2^n-1}=X^{2^n}$. These yield single-time readouts at arbitrarily deep moving layers. One concrete consequence covers the entire original progression: $A_2=X$ and the actual depth-21 eastern bond is black at age $19+d$ for **every** $256\mid d$. Thus for every positive qualifying width a single genuine ray already supplies the required odd bit. Removing it from the recorded sources complements $J_d$. Keeping only this one ray gives an explicit forcing that satisfies every generic doubling and consecutive-width identity and has odd parity on every positive multiple of 256. It is a counterexample to deducing an even width from those identities alone. The contribution of the other genuine bonds is essential. [Physical ray response](RayAction.lean) · [Mask algebra](MovingPoly.lean) · [Actual depth-21 clock](Live21.lean) · [Exact removal](Region.lean)

A deeper cancellation uses the following independent properties of the genuine singleton:

1. For $2^{19+k}\mid d$, the source word on this ray at the times sampled by the mask agrees with its word from age 18. In that early evolution a source at offset $s$ is outside the singleton support unless $k\le17+2s$. At the same time the mask has degree at most $\lfloor k/2\rfloor$. Only the last nine possible offset times remain. They use western cells of depths $17+2s-k$ and $18+2s-k$, both within the first 19 western diagonals.
2. The 19-bit western state at age 274 repeats at age 282. The autonomous western recurrence extends this eight-tick repetition forever. Characteristic-two coefficient identities determine how the last nine mask coefficients change as $k$ increases. Both the recorded bits and their weights are needed.
3. Let $a(k)$ denote the resulting aligned layer bit. For $k\ge528$,
   $$
   a(k+32)=a(k)+[k\equiv1\pmod4].
   $$
   In the coefficient comparison the two exceptional western bonds are at depths one and zero. The first is white and the second fires. Their contributions give precisely the displayed correction. The least eventual period of $a$ is 64. Across any 32 starting indices, the correction is one eight times. The XOR of the corresponding full 64-layer block is therefore zero.

For $k\ge528$, $k+64<d$ and $2^{19+k+63}\mid d$, **deleting all genuine sources at eastern depths $19+k$ through $19+k+63$ preserves $J_d(18+d,0)$ exactly**. This statement covers the physical source response, without assuming eventual center periodicity. It provides arbitrarily deep cancellable bands. At a single fixed width the phase condition can cover only finitely many such bands. The period 64 belongs to the sequence of aligned *layer contributions indexed by depth*; the individual firing words have different periods. [Folding to early singleton rows](EastFold.lean) · [High coefficients](High.lean) · [Western clock](WestShort.lean) · [Exact period and block XOR](FringeFold.lean) · [Physical deletion theorem](PhysicalBand.lean)

## Clock-free cancellation over the full outer region

Pair the two physical sources at each common depth from the two edges. Put $V_h=R_h+D_h$ and let $S_h^{\rm pair}$ be the XOR of the two source streams. The nonlinear Rule 30 update gives
$$
S_h^{\rm pair}=(1+E)V_{h+1}+V_h+V_{h-1}\quad(h\ge1).
$$
For $0\le k\le d-2$, multiply the identity at depth $19+i$ by $A_i(E)$ and sum for $0\le i\le k$. The recurrence for $A_i$ cancels every strictly interior diagonal. What survives is
$$
V_{18}+A_{k+1}(E)V_{19+k}+(1+E)A_k(E)V_{20+k}.
$$
This is an identity for the physical response of the paired strip. It holds before imposing periodicity. At $t=18+d$ and $256\mid d$, $V_{18}=1$ by the inherited edge certificate. Call the other two terms together $S$. [Nonlinear flux calculation](Flux.lean) · [Physical strip and endpoint](Joined.lean)

Take $k=d-2$. Inside the causal region, the omitted sites at elapsed age $s$ are exactly the ones with $|x|\le s$. Let $I$ denote the response of their recorded quadratic emissions; the support bound also requires $|x|+s<d$. We obtain
$$
J_d(18+d,0)=1+S+I.
$$
Thus for an annihilating width on a periodic tail the necessary requirement $J_d=1$ becomes $I=S$. The surviving one from the outer strip is the same one already present in the stationary telescope. Counting it twice as independent evidence would give a false contradiction. One qualifying $I\ne S$ per proposed period and transient would suffice. Neither the inner-cone identity nor the aligned sector cancellation forces that mismatch. [Causal extensionality and complete partition](Interior.lean) · [Formal implication for every proposed period](Qualified.lean)

## Regression and qualification

| Width | Starting age | Full $J_d$ | Genuine depth-21 ray | All other bonds |
|---:|---:|---:|---:|---:|
| 512 | 530 | 0 | 1 | 1 |
| 1280 | 1298 | 1 | 1 | 0 |

The controls independently evolve the true singleton and a packed additive field driven only by its actual adjacent-black products. Lean relates the coefficient-mask evaluation of that second field to the source recurrence, then kernel-checks both values. Neither finite control addresses an arbitrary onset. [Kernel-checked source evaluation](Controls.lean) · [Exact remaining-field controls](Joined.lean)

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex developed the RULE30-026 arguments and Lean proofs. The temporal polynomials use the classical Dickson/Chebyshev identities. The source definitions, diagonal clocks and bitpacked singleton semantics come from the official kit. The work reuses the RULE30-007 19-bit certificates and RULE30-025 telescope; all 026 source and replay records are stored separately. No priority claim is made. Reproduce with `bash replay.sh /path/to/Rule30PrizeKit`. The two recorded runs use separate kit checkouts on the same host. [Verification records](evidence/) · [SHA-256 manifest](SHA256SUMS)
