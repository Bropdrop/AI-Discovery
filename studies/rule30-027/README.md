# RULE30-027 · Boundary Schism

The unconditional Rule 30 prize theorem remains open in this study. Two ticks of the actual nonlinear source can be replaced everywhere by a four-cell selector. A separate result erases an initial portion of the full central cone at arbitrarily late qualifying widths. What remains is to force a disagreement between the surviving genuine emissions and the boundary on the same singleton history.

The baseline is RULE30-026 at `d36a964b4f4571492d96b830bd148c880cf7c72a`. Write $A=18+d$, $Q(t,x)=u_t(x)u_t(x+1)$ and let $J_d$ denote its weighted width-$d$ response at age $A$ and site 0. For positive $256\mid d$, the baseline proves $J_d=1\oplus S_d\oplus I_d$. Here $S_d$ reads the two inner boundary diagonals and $I_d$ is the response of emissions at elapsed ages $s$ and sites $|x|\le s$ inside $s+|x|<d$. For each proposed period $P>0$, RULE30-025 gives a step $K(P)>0$ divisible by 256. Periodicity after $T$ would require $S_d=I_d$ at every positive multiple of $K(P)$ with $A\ge T$. The baseline source hashes, official partial checker, standalone replay, axiom audit and controls were reproduced. [Baseline proof](../rule30-026/Qualified.lean) · [Fresh replay](evidence/baseline.log)

## A nonlinear rule for compressing two ticks

For any forcing $q$, combine two ticks at a site by $q'(t,x)=q(t+1,x)\oplus q(t,x-1)\oplus q(t,x)\oplus q(t,x+1)$. Take these values at every other age and site with the chosen offsets. A width-$d$ response on that coarse lattice equals the entire width-$2d$ response on the original lattice. Induction in width proves this from the forced recurrence. The same compression can be iterated. [Transfer and iteration](NestTransfer.lean)

For the actual $Q$, set $(a,b,c,e)=(u_t(x-1),u_t(x),u_t(x+1),u_t(x+2))$. Substituting the two new Rule 30 cells into $Q(t+1,x)$ and combining the three original bonds gives the following exact selector.

| Condition | Effective emission |
|---|---|
| $e=1$ | $a$ |
| $e=0$, $c=1$ | $1-a$ |
| $e=c=0$ | $b$ |

In a pair of white retained cells ($b=e=0$), the emission is $(1-a)c$. Thus two neighboring effective emissions cannot both fire across three consecutive white retained cells. This is a restriction on *joint* genuine emissions. The intermediate cells matter. At age zero the odd sublattice is entirely white, but its effective emissions at $-1$ and $1$ are different. Even an arbitrary translation-independent function of that whole retained row cannot provide the missing value. The selector is proved for the first compression of the genuine source. Applying it unchanged to each later compressed row would require a further closure theorem. [Selector, exclusion and singleton counterexamples](NestBond.lean)

## A late cone and a sparse boundary at the same widths

For $3\cdot2^r\mid d$ and $L\le2^r$, **all** emissions in $0\le s<L$, $|x|\le s$ have zero combined response. This holds for any forcing on that region. To prove it, set the forcing to zero elsewhere. At widths $n\ge L$ the response recurrence is homogeneous. Squaring the recurrence in characteristic two doubles its time and width increments. Time shifts by $2^r$ then vanish on this finite word, giving width period $3\cdot2^r$. Propagate that equality backward in width inside $s\le n$. The only new terms are the inputs at radius $n+1$, which vanish there. At $n=s=0$ the comparison is with width zero. Allowing one more spatial site on each side changes the answer to exactly the XOR of the two new sites at each tick. [Prefix deletion and actual late cone](BondErase.lean) · [Sharp one-layer formula](BondFringe.lean)

Choose the step $K$ from the baseline *before* choosing $r$, let $m=3K$ and set $d=2^r m$. The first $2^r$ elapsed ages of the inner cone can now be dropped at all such widths, a fraction $1/(3K)$ of the width. Arbitrarily large lower bounds on the prefix and arbitrary transients can be accommodated together. On the same sequence of widths the seam requires only fixed-base reads at stride $2^r$ and $r$ dyadic pairs of fixed-base reads. For a pure dyadic width this simplifies to the initial reflected nearest neighbors and the reflected pairs at elapsed times $1,2,4,\ldots,d/2$. Pure dyadic widths alone need not lie in a prescribed progression. Independently, the actual live depth-21 bond forces an eastern diagonal change before the end of the seam's sampling horizon at every positive multiple of 256. At width 1280 that change is compatible with $S_d=I_d=0$. [Scaled seam and nonlinear front change](JointSeam.lean) · [Joint statement with arbitrary period and transient](Progression.lean)

The deep eastern 64-layer result has a different alignment cost. Starting at index $k\ge528$, at width $d>0$ its clock certificate covers exactly $64\lfloor(\nu_2(d)-18-k)_+/64\rfloor$ consecutive layers, where the numerator is truncated at zero. The required clock valuations occur arbitrarily late on multiples of any given step. The deepest layer certified in this way is at most $\log_2 d$, even along a selected subsequence. This bounds what the certificate covers. It leaves open further physical cancellations. [Joint alignment and deletion](Alignment.lean)

## A finite-seed counterexample with the same boundary data

For every width $d=4m+4$, put $A=18+d$ and $N=A+d-1$. Compare the singleton initially at $N+1$ with the two-cell seed at $-N,N+1$. **Their outer boundary XOR is one and their seam parities are equal, yet their core parities are zero and one respectively.** These are two genuine Rule 30 histories. The seed locations depend on the width. Both histories have a white western and black eastern sample at the outer cut, the reverse of the centered singleton's ordered pair. The example rules out determination from the boundary XOR and seam alone across finite seeds. A proof may still use that ordering or the full centered singleton ancestry. [Counterexample and correspondence with the baseline definitions](CounterCone.lean)

Here is why the counterexample holds. Up to absolute age $N$ the two singleton cell cones remain disjoint. Only at age $N$ do their two black fronts create a shared quadratic bond, at site zero. Each singleton separately emits no bond in the sampled diamond. The two-seed core therefore gives exactly the last central bond, which has coefficient one. For the first seam mask, the only possible new front sample is at elapsed age $d/2-1$. It is odd, while the mask is a polynomial square sampling only even ages. For the second seam mask the only possible change is one site inside the expanding right edge, at elapsed age $d/2$. That cell is white at this even absolute age. This verifies equality of the seam independently of the full-center telescope.

The same first-contact argument gives a more general limit. For any nonempty finite binary mask on spacetime bond sites, choose a selected site $(t,x)$ of maximal time. Probe with the singleton at $x-t$, the singleton at $x+t+1$, and their union. The XOR of the three genuine masked readouts is one. Earlier sites see at most one seed, and at age $t$ only the chosen bond sees the two meeting fronts. In particular no nonempty finite XOR of distinct bond sites vanishes for *all* seeds of size one or two. This includes masks spanning many time slices. For a different experiment a single central flip at restart has at most one exterior bond discrepancy, at the first extinction of its westernmost discrepant cell. Its truncated full response on the aligned widths detects that extinction exactly. A period shift of the actual singleton need not be a one-bit flip. [Finite-mask separation](Collision.lean) · [One-bit perturbation](BondPulse.lean) · [Perturbation readout](BondFringe.lean)

## A genuine cancellation inside the core

At width $2^r\le d<2^{r+1}$, retain the entire source age $s=2^r-1$ of the core. Its response consists of just the reflected pair at radius $d-2^r$, counting the origin once. This follows from the impulse polynomial and finite spatial summation. At other dyadically spaced ages there is also an exact restriction to a smaller lattice of sites. [Impulse coefficients](NestCoeff.lean) · [Individual impulses](NestSlice.lean) · [Whole source age](NestWhole.lean) · [Rescaling on all dyadic lattices](NestRescale.lean)

| Width | Age $A$ | Seam terms | $S_d$ | Selected age's contribution | All other core ages | $I_d$ | $J_d$ |
|---:|---:|---|---:|---:|---:|---:|---:|
| 512 | 530 | 0, 1 | 1 | 0 | 0 | 0 | 0 |
| 1280 | 1298 | 0, 0 | 0 | 1 | 1 | 0 | 1 |

At width 1280 the source at absolute age 2321 fires at $+256$ and is zero at $-256$. The remaining core ages contribute exactly one and cancel it. The independent drive of the core uses six readings $0,1,0,1,0,0$. RULE30-026's isolated depth-21 forcing still gives odd parity at every positive multiple of 256 under all generic doubling identities. Only the joint nonlinear dynamics can impose the additional conditions sought here. [Verified core controls](ControlCore.lean) · [Direct seam masks](ControlSeam.lean) · [Exact canceled slice](NestControls.lean) · [Isolated-ray baseline](../rule30-026/Region.lean)

## Remaining question and reproduction

No argument here forces the XOR of the genuine late-cone emissions to disagree with the sampled seam on any width for each proposed period and transient. The counterexamples and the exact dyadic reductions identify why a local switch, a single asymmetric source age or a boundary-only prediction cannot supply that conclusion on their own.

David Boyd (Bropdrop) directed the research. OpenAI Codex developed the proofs and reproducibility materials. The study uses Wolfram's official definitions and diagonal results, the RULE30-025 forced response and the RULE30-026 boundary decomposition. The scope is partial mathematics. To reproduce on Lean 4.35.0, run `bash replay.sh /path/to/Rule30PrizeKit` from this directory with a kit revision allowed in `prepare.sh`. The script rebuilds the checksummed baseline, assembles the local Lean modules in dependency order, runs the official partial-claim checker and standalone kernel replay, audits transitive axioms, and reproduces both width controls. The two recorded replays use different kit checkouts on the same host. [Verification evidence](evidence/) · [SHA-256 manifest](SHA256SUMS)
