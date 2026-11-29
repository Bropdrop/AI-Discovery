# How often the western parity and the eastern square occur

Assume the centered Rule 30 singleton has period $P>0$ from time $T$. The four-visit test would detect a contradiction on four launches one period apart if the next centers are white, the eastern words cover 00, 01, 10 and 11, and the XOR at western site $-2$ is zero. We can now force this western zero arbitrarily late, at the right center color and the original stride. For an alternating center, we can also force the full eastern square arbitrarily late on four **consecutive** visits. Their coincidence is still open. [Earlier four-visit identity](../overlap/JointTiming.lean)

## The western condition at every proposed period

Given any $a\ge T$ and $n\ge1$, let a window starting at $A$ read $n$ rows at stride $P$. There is an $A$ with

$$a\le A<2a+2P+nP$$

for which the next center is white. Between the window starting at $A$ and the window starting at $A+P$, three things happen simultaneously.

* Western site $-1$ keeps its XOR.
* Western site $-2$ changes its XOR. One window is even and the other odd.
* The parity of the number of eastern 00 words changes.

Both windows have the same next-center phase. At $n=4$, the start of the even window lies between $a$ and $2a+7P$, with strict upper bound. The theorem supplies the western part of the four-visit test for every candidate period and arbitrarily late cutoff. [Quantified Lean theorem](WhitePhaseParity.lean)

Here is the underlying event. Put $H=nP$ and compare column $-1$ with itself $H$ ticks later. A black center forces agreement at that western neighbor because its value is determined by the next center. There is a black center within the next $P$ ticks under the candidate clock, by the official exclusion of an eventually constant center. The singleton finite-window theorem forces a later disagreement at $-1$ within an explicit time interval. At the first transition between agreement and disagreement, the two rows agree at the center and at $-1$. The update at $-1$ then requires a difference at $-2$. At the next tick the center must be white, since the western neighbors now differ. Their eastern neighbors differ too, to preserve the second center. Hence exactly one unshared launch has eastern word 00. The common $n-1$ launches cancel on sliding the window. This is what puts the western toggle and eastern toggle on the same two windows. [Window theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean) · [Slide identity](../overlap/CorrelatedWindows.lean)

There is also a uniform phase result. One can choose a single $B\ge T$ and a single multiple $Q=qP>0$ before choosing the length $n$. At all $B+kQ$, the western neighbor has a constant launch value and the next center is white. For every $n>0$, arbitrarily late slides on that same phase change the XORs of site $-2$, of site $+1$ one tick later, and of the launch indicator of 00. The proof chooses the first transition from an eventually periodic to a nonperiodic sequence of western-neighbor readings when traversing the clock phases from a black phase. Refining the stride fixes the preceding value on a residue where the successor remains nonperiodic. This also identifies the limitation of the conclusion. On the selected phase all three sampled quantities agree with that nonperiodic successor sequence up to fixed bit flips. [Fixed phase and synchronized changes](FixedOnset.lean) · [Phase selection](WesternParity.lean)

## Consecutive full squares under an alternating clock

If the center eventually alternates, then **after every onset**, some four consecutive black ticks of that clock, separated by two elementary updates each, exhibit all four eastern words exactly once. The word at a black tick is the ordered pair of actual cells at sites 1 and 2. The conclusion uses the true singleton through masked Jen. [Singleton theorem](AlternatingSquare.lean)

The proof tracks six eastern cells and the preceding two sampled word codes. Take two physical updates from one black tick through one white tick to the next black tick. The exterior input at site 7 is free on each of the two updates. Deleting transitions that complete all four words covers all possible paths avoiding a square. A finite certificate proves that every such infinite path eventually repeats the 00 indicator every twelve sampled visits. A separate graph construction with direct per-site updates finds 1,024 states, 1,792 allowed edges and three cyclic components of periods 2, 3 and 4. At a black center, the eastern neighbor on the following white tick is exactly the indicator that the current eastern pair is 00. Avoidance would therefore make that neighbor repeat every 24 ticks on the white phases. The official masked Jen theorem rules this out. The width-six calculation proves a universal path statement on a fixed strip, and the singleton implication quantifies over all transients. [Finite certificate](AlternatingLock.lean) · [Rank generator](make_alternating_ranks.py) · [Independent graph calculation](check_consecutive.py) · [Graph transcript](evidence/independent-strip.log)

## Why adjacent occurrences can still conceal one another

On a black–white–black center segment the exact two-tick update reduces to

$$u(t,-2)=\mathbf 1_{(u(t,1),u(t,2))=(0,0)}.$$

Therefore each full square along a putatively alternating center has exactly one black western bit at depth two. An even window at that phase contains an even number of 00 words. An independent singleton argument would have to force a coincidence that these consequences of the clock forbid. Combining the two recurrence theorems cannot establish it.

The separation can be one slide wide forever. A genuine Rule 30 orbit with spatial period 155 and temporal period ten has an alternating center. At every $A\equiv8\pmod{10}$ the four eastern words are 00, 10, 11, 01 and the western XOR is odd. On shifting the launch by two ticks the words become 10, 11, 01, 11 and the western XOR is even. Three visits are shared. The center agrees at lag two forever. The Lean proof checks each of the 1,550 local updates on the tile and lifts them to the entire integer line. The orbit has infinite spatial support and supplies a counterexample to the inference from separate recurrence or adjacent windows. Its finite temporal period also means it cannot reproduce the all-length nonperiodic phase conclusion above. [Verified orbit and adjacent windows](PeriodTenControl.lean) · [Fixed-period discovery calculation](periodic_control_search.py)

The proof obligation that remains is a violation on the **same** genuine singleton observations for each $P,T$, or another independent obstruction. The all-period result supplies white-next-phase even windows. The alternating result supplies recurrent full squares at stride two. Neither provides a universal center discrepancy.

## Qualification and attribution

David Boyd (Bropdrop) directed the study toward successive compensation events. OpenAI Codex developed the proofs, finite certificate and controls. The official kit already contains Jen's theorem, the finite-window bounds, earlier period-two reductions, white-phase strip restrictions and aperiodicity results for black- and white-phase arrivals. This study checks a different sampled observable on four consecutive black visits. Historical priority outside the consulted material remains unestablished. [Official alternating arrivals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30AlternatingArrivals.lean) · [Earlier width-six result](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth6.lean)

The first RULE30-040 publication is preserved at commit `07f354918d44ee52722d8862df0b5d3097b45d16`. The continuation imports its exact sliding-block source. The two official-kit checkouts ran on the same host, each with Lean 4.35.0, an official partial-claim check, standalone kernel replay and transitive axiom audit. [Verification records](evidence/)

From this directory, run

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
python3 check_consecutive.py
```
