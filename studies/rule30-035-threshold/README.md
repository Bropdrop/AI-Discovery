# RULE30-035 · Matching depth and the three-fifths threshold

**Wolfram Prize Problem 1 remains open.** This continuation tests two distinct requirements of the inverse reconstruction proof. A pair of singleton observations must agree for a sufficient fraction of their absolute age, and the agreement must extend backward along a suitable sequence of genuine nonlinear constraints. We obtain a conditional quantitative lower bound for the first requirement, localize genuine resets, and establish a sharp limitation for two-tick reconstruction.

## Quantifiers and a lower bound on the actual match fraction

Suppose the centered singleton has center period P>0 from age T. Fix any N≥T as the first permitted start and write m(t)=c(t) OR u(t,1). For n whole periods define C_N(n) as the number of distinct words of length nP in m beginning at N+jP, over all j≥0. This quantity refers only to the actual singleton.

There are two starts a=N+iP<b=N+jP, with j≤C_N(n), and a first masked discrepancy at offset k such that

    nP ≤ k < b,             k/b ≥ nP / (N + P C_N(n)).

Take C_N(n)+1 starts and select two with the same word. The finite-window theorem of Jen forces their first disagreement before offset b. This uses the singleton edge as well as center periodicity. No estimate for C_N(n) is assumed in deriving the ratio. For an arbitrary number h of ticks one also has the unconditional lower bound h/(N+P·2ʰ) for some same-phase pair under the center hypothesis. The latter lower bound tends to zero as h increases. [Lean proofs](MatchRate.lean) · [Age and white-run estimates](../rule30-035/ForkAge.lean)

In particular, **3(N+P C_N(n))≤5nP+2** suffices for one actual fork with 3b≤5k+2. If C_N(n)/n falls below 5/3 by a fixed positive amount at arbitrarily large n, the transient cost is eventually absorbed for that N. This is a sufficient complexity estimate. No such estimate is established for the singleton. Even a fork meeting the numerical test still requires backward constraints reaching its later western edge.

## How short can same-phase matches be?

Two explicit controls test what follows from the observable equations.

* For the alternating clock, the entire Rule 30 evolution on sites x≤1, with an external input at x=2, admits exactly the white-phase neighbor words with no consecutive black samples. In one such history the black samples occur at square markers. Two consecutive markers determine their absolute position because successive square gaps are strictly increasing. Every same-phase repeated block has sublinear length relative to its late observation age, while the mask is nonperiodic. This defeats deductions using even infinitely many western layers and the nonlinear equation at the first eastern neighbor. The proof specifies the eastern boundary input; its membership in a full singleton evolution is open. [Driven half-line, explicit estimates and nonperiodicity](ThinMatch.lean)
* A distinct four-column control has periodic center 0110111. It encodes successive binary numerals on its two white phases. Two same-phase starts a<b with H matching mask ticks satisfy H≤14(⌊log₂(b+3)⌋+1)+12. **For every b≥256 the strict bound is 5H+2<3b.** Both the center update and the update at its first eastern neighbor hold at every tick. The mask is nonperiodic. The construction makes no claim about an unconstrained full-line evolution. [Encoding and exact threshold exclusion](NumeralMask.lean)

These controls show why a logarithmic lower bound for some repeated words and aperiodicity of the mask do not guarantee a positive limiting match fraction. Neither control discharges the additional constraints from the full eastern dynamics and centered ancestry.

## Actual resets and their spatial order

For the singleton at every age t≥2 there is a verified reset in its first eight western cells. At even t it is 010 starting at 3−t. At odd t it is 011110 starting at 2−t. This follows by induction on the closed eight-cell western-diagonal recurrence. Each reset forces a black cell immediately west of its starting site in the preceding row. The final white site of any compatible earlier reset must lie strictly west of that black site. For either displayed reset, the necessary preceding black run would already be outside the singleton. Thus these particular resets can end a backwards chain but cannot take even one further reverse step. [Singleton anchors and termination proof](WesternAnchor.lean)

There is also a fixed finite strip around any spatial five-site discrepancy where a genuine reset must occur during the next five rows. The proof establishes a common starting index for coloring a reset-free ray, applies the official five-row strip theorem and uses compactness to obtain a uniform finite margin. The margin is existential. More specifically, suppose c has period P on its tail and c(S+10) differs from c(S+5) there. A spatially 5-periodic Rule 30 row satisfies F¹⁰=F⁵, as checked on the 32 possible ring states. The temporal mismatch therefore forces a spatial five-site discrepancy inside the finite light cone. For every m≥0 some genuine reset lies in one fixed strip [−W,18] during [S+mP,S+mP+4], with W independent of seed, period and age. Every periodic tail that changes under a five-tick shift supplies such an S. The argument gives positive temporal frequency in a fixed strip; continuing west across successive reverse ticks requires additional information. [Localization](UniformFive.lean) · [Official five-row theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30ResetFreeStrip.lean)

In the full Rule 30 wave u(t,x)=1 exactly when (x+2t) mod 5<3, the center has least period five and adjacent black bonds occur. Every positive maximal black run has length three. The wave contains no inverse reset of any admissible length anywhere. Finite truncations reproduce arbitrarily old finite observation boxes. This wave has a periodic mask and a spatially periodic initial configuration. The separate period-36 concealment control remains preserved, including its sub-age exclusion for simultaneous center and mask agreement. [Reset-free nonlinear wave](NoReset.lean) · [Period-36 origin](../rule30-034/EtherFork.lean) · [Period-36 quantitative test](../rule30-035/EtherAge.lean)

## Two ticks of coupled nonlinear inversion

Let f be a full input row and F the Rule 30 map. Suppose that every input with the same two-tick output as f on the entire western half-line x≤r must agree with f on all x≤s. Identifying a Boolean with 0 or 1, the exact lower bound on lost sites is

    r−s ≥ 8 + (F²f)(r) − f(s).

The proof propagates all sixteen possible four-bit boundary states for the inverse of F². It constructs genuine full-line inputs realizing those states. Thus the test accounts for the complete western output, including correlations between the two ticks. A loss of seven sites requires a white output endpoint and a black input endpoint. In a concatenation the intermediate endpoint bits cancel: q two-tick blocks lose at least 8q−1 sites. A fixed alternating Rule 30 row attains the seven-site exception and the repeated eight-site cost. An additional theorem covers finite-support trial inputs under explicit synchronizing markers in both output layers. [Proof, finite-support hypothesis and sharp example](Coupled.lean)

Consequently even this broader class of two-tick reconstructions requires **3b≤5k+2** to reach the later singleton's occupied edge. Its scope is iterative determination of a whole western prefix against all trial completions at each two-tick step. A longer joint inverse, a certificate of one isolated bit, or restriction to both samples of the same singleton orbit is outside the sharpness proof.

## Unresolved step and reproducibility

No result forces the same pair to have both sufficient relative depth and ancestral constraints covering the later edge for every proposed P and T. The logarithmic and square-marker examples isolate the missing full-eastern constraint, the terminal edge markers isolate the missing spatial order, and the exact endpoint potential rules out a uniform two-tick speed improvement within its stated class. These limitations do not establish the impossibility of a different proof.

David Boyd (Bropdrop) directed the investigation. OpenAI Codex developed the proofs and conducted the checks. The official Jen theorem, Lowry's reset language and the Wolfram kit's five-row results are prior ingredients, as documented in the linked source. The core ancestry study and its verification files remain at source c0741eca362b944c21cc65d44d0ab7b94256a037 and release ea24fa68cb3a32f83ac4583a3198719726621c1f.

Run the following in this directory with a supported pinned Wolfram kit and its Lake dependencies. The partial-claim checker, standalone kernel replay, and transitive axiom audit use the same assembled source. The two recorded runs use separate pinned official checkouts on the same host.

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```

[Verification records](evidence/)
