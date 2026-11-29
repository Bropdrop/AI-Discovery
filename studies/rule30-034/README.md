# RULE30-034 · What the center fails to distinguish

**Wolfram Prize Problem 1 remains open.** We derived a consequence of a periodic center for two limits of the actual singleton, then constructed two unrestricted Rule 30 histories which satisfy that very consequence while their centers remain identical forever. A separate finite-ancestry theorem shows why checking a central box, both expanding edges, several exact ancestor generations and a specified class of global parity measurements together still does not identify the singleton. These two counterexamples have different quantifiers.

## The direct contradiction attempt

Assume the centered singleton has period P>0 from age N. Write c for its center and m(t)=c(t) OR u(t,1) for the part of its eastern neighbor used by the update. Masked Jen implies that m is not eventually periodic. This invocation uses the genuine centered-singleton hypothesis. [Official masked theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)

Read m in blocks of P ticks. If every sufficiently long block history occurring late uniquely determined its next block, the finite set of histories would evolve deterministically and eventually cycle. There must therefore be arbitrarily long pairs of matching past words with different continuations. Phase selection and compactness produce **two entire histories U,V sampled at the same phase of the same singleton**. Their centers agree at every integer time. Their masks agree for every t<0 and first disagree at t=0. A separate extraction works for the unmasked neighbor. Each finite spacetime patch is seen at arbitrarily late singleton ages. [Extraction](HistoricFork.lean)

At that first disagreement, the center is white and the two right neighbors differ. Solving the exact update for the western bit gives

    u(t,x−1) = u(t+1,x) XOR (u(t,x) OR u(t,x+1)).

Consequently the first difference at site −1 occurs at time 0. The first difference at site −2 occurs at time −1. Induction gives the exact first time at every western site: at site −n−1 the histories agree for all t<−n and disagree at t=−n. This excludes every pair of fully periodic mask histories, including the two alternating comparison histories used in RULE30-033. [Western reconstruction](HistoricFront.lean)

### A genuine nonlinear counterexample to the proposed contradiction

There exist two complete solutions of **Rule 30 itself** with identical centers of least period 36, satisfying the same white-center event and all the western first arrivals above. The same pair additionally has an eastern difference at x=1−t at every t≤0, with agreement on 0≤x<1−t. At t=0, discrepancies on both sides of the white center cancel. Their common center continues forever. [Combined counterexample](EtherFork.lean)

One solution is the periodic spacetime pattern verified in RULE30-033. It has a white incoming diagonal. At a horizon H divisible by 36, flip its initial site H+1. The first signal moves left at unit speed along open Rule 30 gates, reaching site 1 at time H. All earlier samples at that site and all center samples through H are unchanged. The official realization theorem allows the prescribed center to continue while retaining the starting eastern ray. Driven eastern evolution consequently retains the finite incoming signal. Recenter these histories at H and take a diagonal limit. Western reconstruction then forces the entire compensating signal in this very pair. This construction does not establish that the two histories are limits of one singleton orbit. [Periodic background](../rule30-033/RayEther.lean) · [Finite signal](../rule30-033/Incoming.lean)

There is also a linear control on the *actual Rule 150 singleton*. Its center stays black, while its right-neighbor sequence satisfies a(2t)=0 and a(2t+1)=1 XOR a(t). At ages 2^k−1 and 2^(k+1)−1, that neighbor differs at the central sample and agrees at every nonzero signed offset of magnitude less than 2^k. Rule 30's white-center event and nonlinear compensation are tested separately by the period-36 construction. [Rule 150 control](Front150.lean)

## How much of the singleton ancestry is visible?

Suppose a finite row has occupied endpoints exactly −A and A, with A>0. Fix any m-bit word as the next m center samples, including the present sample if m>0. Among the rows with these endpoints and this word, **exactly one in 4^k has a finite k-tick predecessor** whenever 2k+m≤A. This is an exact ratio of cardinalities. It makes no probability assumption about the singleton.

The endpoints fix the putative ancestor radius to A−k. Rightmost-difference propagation makes the ancestor unique when it exists. In the indicated range, the m observed center values use m distinct leftmost ancestor bits that remain free. Prescribing those bits' outputs removes exactly m degrees of freedom in either count. At full depth k=A, the only row with such an ancestor is the actual age-A singleton row. The counting range matters: for A=2, k=1 and a prescribed black present center, four rows have the given hull and center, and none has a finite predecessor. [Counts, saturation and boundary case](Genealogy.lean)

Exact recognition is already nonlinear at **one** ancestor tick. Scan a finite target row from its white eastern exterior using the backward two-bit state. There is a family with m selectable interior sites, fixed occupied endpoints and optional fixed padding, for which a finite predecessor exists exactly when all m selected bits are white. Any multilinear polynomial over GF(2) deciding ancestry on this family must contain the monomial of degree m. The two-black-marker control has a finite Rule 150 predecessor and no finite Rule 30 predecessor. This rules out a uniform bounded-degree polynomial classifier of finite ancestry on all rows. The rule itself still admits exact finite-state scanning. [Decoder, degree theorem and control](AncestryDegree.lean)

## What finite parity and edge tests can miss together

Fix k desired ancestor ticks, a central box of radius W and duration H, outer collar thickness R, and m binary tests. Each test may XOR arbitrarily many local readings across the spacetime diagram, including quadratic bonds and other nonlinear Boolean functions. Require that the initial sites which can influence **each individual reading** span at most D positions of distance. The locations and number of readings in an entire test are unrestricted. In particular the tests can depend on the tested age and cover the occupied row.

Choose an older radius B satisfying

    k + H + W + 1 + m(D + 2k + 1) + R < B.

There is a finite shadow row at age B+k, itself descended for k ticks from a genuine finite row, with all of the following properties.

* It has the same centered occupied endpoints as the singleton and passes all m parity tests with the singleton's exact values.
* Every sample of its central spacetime box agrees with the actual singleton through H ticks.
* Both exterior collars, including the two occupied edges, agree with the expanding singleton for **every future tick**.
* Neither this row nor any of its descendants belongs to any translated single-seed orbit.

The construction places m+1 separated possible defect sites at an older age. No individual reading can see more than one. Consequently the XOR of its test contributions is affine in the defect choices even though the local evolution and reading may be nonlinear. An m-bit linear map on m+1 switches has a nonzero kernel vector. Use this vector to preserve all test outputs. The rightmost changed cell then persists at the same depth from the advancing eastern edge. The occupied endpoints fix the age and translation of any putative singleton match, so it can never rejoin that orbit. Retiming the tests by k ticks establishes the finite-ancestry version. A one-tick example with two neighboring flips shows exactly where the affine argument fails for overlapping influences. [Parity kernel and overlap control](ProbeKernel.lean) · [Physical construction](Geometry.lean) · [Joint finite-ancestry theorem](DeepShadow.lean)

The shadow matches the *actual finite central observations*, whatever their values. This theorem supplies neither an indefinitely periodic finite-seed center nor a limit obtained from the same singleton. A test that compares the whole current row to the exact singleton row is outside the bounded-local-reading class. Tests whose number, causal diameters or ancestral depth exhaust the available interior are also outside the estimate.

## Evidence across the research line

| Operations | Established information | Missing implication |
| --- | --- | --- |
| [001](../rule30-001/)–[006](../rule30-006/) | Rational-prefix tests, left-half parity, backward reconstruction, bounded-budget compactness, counterexamples to discrepancy propagation, and restrictions on enriched traces | A recurrent enriched observation or a different finite ancestor need not distinguish two center readings of the singleton. |
| [007](../rule30-007/)–[010](../rule30-010/) | Hankel and dyadic discrepancies, nonlinear source cones, graph singularity and parity conditions; path pairing and fixed-endpoint stabilization | A spatially nonzero term can vanish in the full stationary readout. Coefficient sparsity gives no odd-parity guarantee. |
| [011](../rule30-011/)–[016](../rule30-016/) | Two-tick compressions, common-packet observations, causal edge isolation for control pairs, and nonlinear bond constraints | A separating row for a tested pair does not give one on a progression for every period and onset. |
| [017](../rule30-017/)–[024](../rule30-024/) | Asymmetric finite sources, a stationary signature, filters, density requirements and genuine cancellations; the emissions at ages 6 and 7 are a control | The later correlated emissions can affect the very center reading being used to detect the earlier source. |
| [025](../rule30-025/)–[030](../rule30-030/) | A center-preserving telescope, the ordered singleton boundary pair, recursive coefficient elimination and persistent discrepancies in every strip of P+2 bond columns | None proves even total emission parity at a qualifying width. Widths 512 and 1280 and the surviving zero-parity cones remain controls. |
| [031](../rule30-031/)–[033](../rule30-033/) | Actual ancestry and recurrent forks, coupled tests, multi-phase readback, all-horizon nonconstant-clock countermodels, permanent matching edge collars | Complete local nonlinear compatibility permits histories whose common singleton ancestry has not been established. Vanishing word-counting density is compatible with recurrence. |

The ancestral count, nonlinear decoder, temporal fork and parity-kernel construction test different aspects of one inference: can a locally consistent compensating pattern be ruled out **on the centered singleton orbit**? The existence of the period-36 control settles the question for the bare nonlinear first-arrival pattern. The finite shadows settle it for the specified finite ancestry, collar and parity tests in the stated range. Neither result rules out a proof using dependencies outside those classes. They imply no undecidability or logical independence statement.

### The remaining mathematical obligation

Under the periodicity assumption the fork worlds U,V must be sampled arbitrarily late from the **same centered seed, in the same temporal phase**. The complete nonlinear control proves no such provenance. Conversely the finite shadow theorem can enforce arbitrarily many specified singleton observations, at a radius large enough for each experiment, without enforcing all ancestry levels back to the same seed at absolute age zero. These are different orders of quantifiers.

For example the point of the western front at relative time −h is at site −h−1. In a patch sampled at absolute age b, that point is at singleton age b−h and eastern diagonal depth b+1. Ruling it out by finite support would require control over h relative to b: if 2h+1>b it is already beyond the western edge. Compactness supplies realizations at arbitrarily large b for each fixed h. It does not supply this inequality.

A proof along the fork route needs an independent same-orbit restriction excluding **all** such paired fronts, or a different argument forcing a nonzero center discrepancy for every P and N. The known whole-row ancestry criterion can distinguish the constructed finite seeds; no established implication makes the recurring *observations* belong only to those seeds. The exact official target remains `Ruliology.CellularAutomata.Rule30Prize.Problem1`.

## Reproduction and attribution

David Boyd (GitHub Bropdrop) directed the research. OpenAI Codex produced the investigations, proofs and checks. The dependency on Erica Jen's single-seed theorem and the official mask refinement is explicit. The source language and regularity of the inverse Rule 30 transducer, characteristic-two linear algebra and compactness are prior mathematical ingredients. Statements here identify what was established in this repository; no priority claim is made for the general tools. [Official Jen formalization and reference](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30Jen.lean) · [Official prize target](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Prize.lean)

The predecessor research is preserved at source commit `2fab6080e4eed8ceee9f7a4bb61099ae403a97f4` and release commit `dc8874cd39dca2ca4960a9139f2c407cf2f36276`. From the repository root, with a supported official checkout and its Lake dependencies available, run

```sh
cd studies/rule30-034
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```

The replay checks the dependency digests, compiles against the named Lean 4.35.0 kit, runs the official partial-claim checker and standalone kernel, and audits local declarations transitively. The two recorded runs use different pinned official kit checkouts on the same host. No complete prize claim was made or submitted. [Verification evidence](evidence/)
