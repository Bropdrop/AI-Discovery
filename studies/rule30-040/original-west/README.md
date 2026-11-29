# Black cells in the original western reconstruction

Start with the genuine singleton center readings up to and including age $T+P-1$. Retain the readings before $T$ and repeat the next $P$ readings forever to obtain $f$. Let $x$ be the unique Rule 30 configuration with that center trace and an all-white eastern half at time zero. Site zero is black. All western sites at depths $0<d<T+P$ are white. An originally black site at any greater depth contradicts the singleton. [Definition and near-site proof](Origin.lean) · [Official realization and uniqueness](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Realization.lean)

## A short alternating witness

Take $T=1,P=2$. The three measured center bits are 110. The prescribed center and the computed eastern readings, from age zero, are

| Age | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| Prescribed center | 1 | 1 | 0 | 1 | 0 | 1 | 0 |
| First eastern cell | 0 | 1 | 0 | 1 | 0 | 0 | 1 |
| Center OR first eastern cell | 1 | 1 | 0 | 1 | 0 | 1 | 1 |

The mask words at ages 1 and 3 both begin 101. Their fourth readings differ. Three equal mask readings suffice for the finite reconstruction proof below with $A=1,B=3$. It gives an original black site in depths 3 through 6. The exact inverse gives these columns, listing times left to right and successive western depths down the table.

| Depth | Column prefix |
|---|---|
| 0 | 11010 |
| 1 | 0111 |
| 2 | 000 |
| 3 | 01 |
| 4 | 1 |

Thus **the first extra black is at site −4 at time zero**. Another comparison on this same driven trajectory shows why the choice of lag matters. With earlier comparison age fixed at 2, lag two fails at offset 2. Ages 2 and 12 agree for 30 mask readings, where 12 suffice, and disagree on the next reading. These facts leave the gate's eventual behavior open. [Lean proof of the finite returns and exact original site](ShortReturn.lean)

## What a finite mask match forces

Let $m(t)=f(t)\lor u_x(t,1)$ be computed from the prescribed clock and its driven east. Suppose the center words at $A<B$ agree for offsets $0$ through $k+B$, their masks agree for offsets $0$ through $k+B-1$, and $x(-k)=1$. Then there is another initial black at a depth

$$k<d\le k+2B.$$

To prove this, truncate $x$ immediately west of depth $k$. If all $2B$ sites following that depth were white, both original cones ending at position $-k-B$ at ages $A$ and $B$ would agree with the truncated evolution. The truncated row's left edge starts at $-k$. It has yet to reach $-k-B$ at age $A$ and is black there at age $B$. The finite masked reconstruction forces those two readings to agree. This yields the contradiction without using any future genuine center samples. When the joint return continues indefinitely, induction on $K$ gives a black in **every** interval $(K,K+2B]$. [Proof and bounds](Gap.lean) · [Official finite masked Jen theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)

For an alternating clock choose a black-phase age $S$ and write $g(h)=u_x(S+2h+1,1)$ for the eastern samples on white phases. For either phase $e\in\{0,1\}$, compare ages $A=S+2i+e$ and $B=S+2j+e$, with $i<j$. For the original anchor $k=0$, the exact required mask window reduces to

$$g(i+h)=g(j+h)\quad (0\le h<j+\lfloor S/2\rfloor+e).$$

If the actual gate meets that threshold once, there is an original black at depth at most $2B$. This test allows a nonperiodic gate. It remains open whether the genuine driven eastern history must pass the test at every proposed alternating onset, or force a black site by another argument. The earlier synthetic nonperiodic gate with gaps of three or five shows why spacing alone cannot give the return. In that gate every period-$p$ sample interval of inclusive span $l$ has $l<2p+90$. Substituting the required window shows it cannot pass when $i+\lfloor S/2\rfloor+e>90$. In particular all pairs fail when that synthetic gate is started at $S\ge182$. Its full singleton realizability was never established. [Exact gate threshold](Alternating.lean) · [Application to the verified control](PriorGate.lean) · [Original gate and finite-strip evidence](../resistant-east/)

## Classes for which a black site is forced

* **Nonconstant clocks.** If every cyclic white run of the measured word immediately follows at least nine consecutive black ticks, then, for every $K$, some depth in $(K,K+2(T+2P+9)]$ is black at time zero. The first such site lies between $T+P$ and $2(T+2P+9)$. The kit's nonlinear shield makes the first eastern site white on the first white tick of each run and black on all subsequent white ticks. This gives equal masks at ages $T+P+9$ and $T+2P+9$ on every corresponding phase. The finite-return lemma supplies the original black sites. For example the measured period-10 proposal at age 1688 has a black in every interval of 3434 western sites. The period exclusion for long black runs was known. The quantitative conclusion here concerns the original reconstructed row itself. [Parameterized proof](Gap.lean) · [Single-white periods and actual ten-tick example](ClockFamily.lean) · [Official nine-black shield](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean)
* **Constant clocks.** A permanently black prescribed center from age $T$ fixes the original western row to black at even depths and white at odd depths from $4T$ onward. A permanently white center from $T>0$ forces the opposite checkerboard from the even depth $4(2T-1)$ onward. In either case the far-west density is exactly one half. In the white case a black initial center sends a black down the right edge to site $+T$ at age $T$. During $n$ white driver ticks the first eastern site ends white precisely when the first $n+1$ eastern sites started white. Therefore site $+1$ is black by age $2T-1$ and stays black. In both cases the mask is permanently one from a known age. Solving Rule 30 to the west gives a stationary checkerboard. Four alternating output bits east of a position fix the preceding input at that position, so the checkerboard can be carried back one tick at a cost of four sites. Rule 150 fails this predecessor test. The kit already excludes period one. The conclusion here identifies every sufficiently deep original bit. [Proof, period-one specialization and Rule 150 control](Stripes.lean) · [Earlier 010 inverse reset](../../rule30-035/)
* **A shorter mixed trigger.** After center drive `011000`, at least one of the first two eastern sites is black, independently of the eastern start. The following drive bit fixes the next first eastern cell to its complement. An arbitrarily long white extension then keeps that cell black. To see the trigger, suppose the two sites ended white. Undoing three white steps forces five white eastern sites immediately after `011`. Undoing the last black step forces the first four sites black one tick earlier. Undoing the preceding black step forces an eastern prefix `00100`. A white driver at the first step cannot produce `0010`: its first two output zeros force three input zeros, its third output one forces the fourth input one, and so its fourth output must be one. Lean checks the local result over all 256 input prefixes of the necessary eight-site cone. Under the same drive, Rule 150 with eastern sites 1 and 4 black gives two white final sites. A strictly alternating clock never contains `011000`. [Proof and control](Mixed.lean)

## The thirteen-tick computation from the inverse alone

At $T=1688$, $P=13$, the first additional black **at the original time zero** is $x(-1702)=1$. All depths 1 through 1701 are white. This measured word fails the nine-black white-run criterion. Both directions of the calculation use genuine center readings only through age 1700. The eastern bit stream is checked by evolving the empty half-line with the prescribed input. If adjacent temporal columns are packed as $E,C$ with the earliest age in bit zero, the western column is `(C >> 1) XOR (C OR E)`. The kernel soundness proof reduces the time horizon by one at every western step. It checks every claimed bit, including the first original one. The previous result at depth 14 concerned the row at age 1688. [Checked original row](Concrete.lean) · [Soundness of both calculations](Inverse.lean) · [Input and certificate](evidence/certificate.json) · [Earlier launch-row result](../period-witnesses/)

## Reproduction

Prepared by OpenAI Codex at David Boyd's request (GitHub Bropdrop), following the prior preservation commit `bc43b154e5cc8205db570958b933b9482304d703`. The two older Thue–Morse control modules are used at their recorded SHA-256 fingerprints. No complete prize claim or submission was made.

Run `python3 make_certificate.py 1688 13 1703` to reproduce the packed certificate, or `python3 make_certificate.py 1 2 8` for the short case. The arguments are onset, period and finite horizon. A null first depth means that the inspected depths contain no extra black cell. Run `./replay.sh /path/to/Rule30PrizeKit` on either pinned revision and `sha256sum -c SHA256SUMS` in this directory. The two Lean 4.35.0 checkouts use the same host and share the dependency cache. [Verifier-pin replay and axiom audit](evidence/kit-5fb5915.log) · [Public-kit replay and axiom audit](evidence/kit-c8d7315.log)
