# Ancestral timing and correlations between successive compensations

For the centered Rule 30 singleton, agreement of two center traces puts an exact deadline on eastern compensation. Comparing four successive visits to one clock phase also gives a nonlinear parity test that no individual arrival time states. This study proves both statements, gives genuine singleton examples of both outcomes of the parity test, and finds a compulsory change across overlapping blocks of arbitrary length under hypothetical periodicity. The universal occurrence of a failed compensation remains open.

## Four successive visits

Write $c(t)=u(t,0)$. Consider the four launch ages $t_i=a+iP$, for $0\le i<4$. Suppose their center bits have one common value $c$ and their next center bits are all white. At each launch read $e_i=(u(t_i,1),u(t_i,2))$ and $w_i=u(t_i,-2)$. If all four possible eastern words occur, then

```
XOR_i c(t_i+2) = 1 XOR (XOR_i w_i).
```

Thus even western parity forces a lag-$P$ discrepancy at one of $a+2,a+P+2,a+2P+2$. The proof works for four arbitrary visits with the stated common center readings. Equal spacing converts the result to a certificate for one proposed period. [Four-visit theorem](overlap/JointTiming.lean)

To see the nonlinear contribution, write the eastern word as $(e,f)$. Two applications of the cellular update express the two-tick center as the western depth-two bit plus a correction over $\mathbb F_2$. When the next center is white and the launch center is black, the correction is $e\lor f$. When both center readings are white, it is $(1+e)f$. Both Boolean functions have quadratic coefficient one. Their XOR over the entire two-bit square is one. For a common black next center the correction is affine and the corresponding XOR is zero. Four finite, reflected Rule 150 seeds have the full square, even western parity and identical center readings through two ticks. [Algebra](overlap/JointTiming.lean) · [Rule 150 control](overlap/JointTimingControls.lean)

| Genuine singleton launch ages | Eastern words in launch order | Western depth-two parity | Centers two ticks later |
|---|---|---|---|
| 16, 37, 58, 79 | 01, 00, 11, 10 | even | 0, 1, 1, 1 |
| 292, 293, 294, 295 | 00, 01, 11, 10 | odd | 0, 0, 0, 0 |

The first row gives $c(18)\ne c(39)$ at lag 21. The second row exhibits the precise compensating parity in the same singleton evolution. [Kernel-checked singleton readings](overlap/JointTimingControls.lean)

## What sliding the block actually forces

Assume a period $P>0$ from age $T$. Choose **any** $n\ge1$ and $a\ge T$. There is a launch $A$ with $a\le A<2a+nP+1$ and $c(A+1)=0$ for which the following happens on two overlapping blocks of $n$ launches. The first starts at $A$, the second at $A+P$, and both use stride $P$.

* The parity of the number of eastern words 00 changes.
* Exactly one of the two western column parities, measured separately at sites $-1$ and $-2$, changes on that same slide.

All interior launches cancel in the XOR comparison. Apply the kit's finite-window masked Jen theorem at lag $nP$ to obtain a pair of white centers with unequal eastern neighbors. At the preceding launches the centers agree, so the eastern two-bit word is 00 at exactly one of the two unshared endpoints. At a white next center, Rule 30 also gives
```
u(t,-2) XOR u(t,-1) = c(t+2) XOR u(t+1,1).
```
The shared second center and the unequal eastern neighbors force the western parity change. This proof uses the expanding singleton boundary through the finite-window theorem. It leaves the starting launch dependent on $n$. [All block lengths and explicit time bound](overlap/CorrelatedWindows.lean) · [Official finite-window result](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)

For $n=4$, two full-square windows would each contain 00 exactly once. At least one window at the compulsory slide therefore misses an eastern word. This explains the precise gap in combining the two theorems. The singleton edge forces a **change** of eastern and western parities on the same windows. It does not select a full square with even western depth-two parity.

A second joint test applies within a run of white centers. Under a white center the right neighbor changes by $r'=r\lor u(2)$. Its readings through the run have a switch time in ${0,\ldots,L}$, including constant runs. The western discrepancies between two synchronized visits occupy the interval between their two switch times. For any number of visits, all nonempty discrepancy intervals relative to one reference visit must share its switch time as an endpoint. If the reference intervals individually have the required shape but their endpoint sets have empty intersection, at most three other visits suffice to certify failure. The four width-two binary profiles 00, 10, 11 and 01 pass every pairwise interval-shape test while failing this collective test. They are a control for the interval tests. An occurrence with a common white drive in the singleton would violate the update. [Simultaneous endpoint theorem](overlap/RunAnchor.lean)

## Where the single-comparison deadline helps

Let $L\ge1$ be the first depth at which two launch rows differ west of their common center. Left-permutivity moves that discrepancy to site $-1$ in exactly $L-1$ ticks while the center traces agree. Every nearer western bit agrees until its turn. By the center update, if the centers agree through tick $L-1$, exactly one of the mask at $L-1$ and the center at $L$ differs. Agreement through $L$ puts the first mask mismatch exactly at $L-1$. Equal eastern prefixes through $L$ force the first center mismatch exactly at $L$ directly from the launch rows. Both cutoffs have finite-seed sharpness examples. [Timing theorem](Timing.lean) · [Launch certificate](TimingCertificate.lean) · [Sharpness](TimingControls.lean)

The eastern arrival can be tested using one actual orbit. Start a pointer at the end of an initially common eastern prefix. At every positive site wait on black and move one site inward on white. The cells through the pointer remain identical under a shared center drive. If the pointer still protects site 1 at tick $L-1$, the first center mismatch occurs exactly at tick $L$. At singleton launch ages 20 and 31, the first west and east differences are at depths 9 and 7. Through tick 8 the pointer follows $6,5,4,3,3,3,2,1,1$. The mismatching centers are at ages 29 and 40. [Moving interval proof](GateBarrier.lean) · [Physical control](DelayedGateExample.lean)

A shared black gate costs the actual first eastern discrepancy at least one tick. If the cell just beyond that discrepancy on its white side is also black, the cost is at least two ticks. The sum of these lower bounds plus the initial eastern depth must fit the western deadline. A stationary concealed front can hold for eight consecutive updates, and nine are impossible. Two adjacent comparisons sharing their middle row must also share a whole remaining diagonal gate product in the case in which the east starts one cell nearer. At every depth there are three finite seeds for which both eastern arrivals meet that deadline. The proof keeps these arbitrary seeds distinct from three launch rows of the same singleton. [Finite control at every depth](overlap/EasternOverlapFamily.lean) One equally spaced singleton triple fails and a second succeeds through its deadline. [Charges](EasternFront.lean) · [Sharp stationary bound](EasternHold.lean) · [Common remaining ray](overlap/EasternSharedRay.lean) · [Ages 42, 51, 60](overlap/EasternOverlapCase.lean) · [Ages 35, 37, 39](overlap/EasternJointControl.lean)

Under a proposed period and from any prescribed launch phase $a\ge T$, one can find $A=a+qP<2a+P$ such that the consecutive returns $A,A+P$ have $1\le L\le P$. If every phase at offsets $K,\ldots,P-1$ is black, $L\le K$ suffices. Every common eastern prefix on those two launches has lost its pointer protection by tick $L-1$. Separately, even without any periodicity assumption, every fixed launch $a\ge2P-1$ has a return among the first $\lfloor a/P\rfloor+1$ multiples with a western or central difference of depth at most $2P-1$. At lag two, settling western diagonals also give arbitrarily deep polarized markers with explicit settling bounds. [Aligned deadline](PhaseDeadline.lean) · [Sampled western strip](WesternWindow.lean) · [Lag-two markers](WesternEdge.lean)

There is a singleton boundary exclusion. When both first discrepancies are at depth $h+1$ and the older row has age $a\le h$, continued agreement requires $a+h\equiv7\pmod8$. In the even crossing case the incoming ray hits the black edge. In the odd case the first and third interior edge diagonals give the remaining modular condition. Arbitrarily long initial segments on the exceptional crossing really can be white. The late bounded-depth pairs above have $h<a$ once $a\ge P$. Applying the outer-edge congruence to the interior is false even for actual singleton rows. Ages 9 and 16 give a balanced depth-two fork, $9+1\equiv2\pmod8$, and center agreement through two ticks. [Congruence and collar control](PrefixEdge.lean) · [Independent interior counterexample](control/Interior.lean)

## Limits and provenance

A genuine Rule 30 orbit of spatial period 84 and temporal period six has an alternating center. From launch phase $3\bmod6$, every doubled lag $2^kP$ with $P\equiv2\pmod6$ has a nonempty eastern compensation event and permanent center agreement. The two adjacent short comparisons and their doubled comparison can all have genuine first discrepancies. This orbit has infinite spatial support. Other verified controls show that for every finite interior window one finite seed can reproduce the alternating period-four orbit on that window while both moving collars agree with the singleton for all future time. The finite seed can depend on the window. [Six-tick orbit](overlap/TripleEther.lean) · [Finite-seed collar control](ControlsTorus.lean)

The sufficient theorem still missing is that for every $P>0,T$, at least one collection of actual singleton launches beyond $T$ violates a necessary compensation condition. The four-visit full-square test, the common-endpoint test and the moving barrier each give sufficient finite certificates. A proof can use any of them or another incompatibility. Persistent eastern variation, sparsity of allowed prefixes and a finite list of successful failures do not give this universal occurrence. The official target remains open.

David Boyd (Bropdrop) directed the investigation and proposed the western timing and eastern-prefix certificates. OpenAI Codex developed and checked the formal results and controls. The work builds on the project's earlier branch-ancestry and white-run results, Jen's theorem, and the official kit's masked, finite-window and diagonal theorems. These checks establish source provenance and proof validity. Historical priority for the individual identities has not been established. [Prior branch ancestry](../rule30-039/BranchAncestry.lean) · [Prior white-run switch bounds](../rule30-035/ForkAge.lean) · [Official kit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/5fb591588cfa869bfdc47946799b5ddd70a903d1)

The source and archives of RULE30-039 were retrieved anonymously before this study. Verification uses Lean 4.35.0 with the official service pin and a second official checkout on the same host. The first aggregate and the successive-comparison addendum each have their own official partial-claim check, independent standalone kernel replay and transitive axiom audit. The small interior counterexample is separately replayed. [Baseline receipt](evidence/baseline-public.log) · [First aggregate record](evidence/qualification.log) · [Successive-comparison evidence](overlap/evidence/) · [Separate control replay](evidence/interior-independent.log)

With the pinned kit and its Lake dependencies available, run the following in this directory.

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
bash overlap/replay.sh /absolute/path/to/Rule30PrizeKit
bash control/replay.sh /absolute/path/to/Rule30PrizeKit
```
