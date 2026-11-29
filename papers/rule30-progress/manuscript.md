# Rule 30 from the singleton: verified exclusions, reconstruction, and the remaining occurrence problem

**A consolidated research progress manuscript**  
Research direction: David Boyd (Bropdrop). Calculations and formal proof development: OpenAI Codex, with the official Wolfram Institute Rule30PrizeKit as the foundational library.  
**Status: the exact Prize Problem 1 remains open.**

This manuscript consolidates the preserved RULE30-040 work and the RULE30-041 support and erosion studies. Its source snapshot is repository commit `06816bd9b125a8a29c1d00a6f696f4286b43d839`, including the checkerboard material preserved at `43839a9483616afb1669d38e4ee560f4f18e35bd`. All source links below are pinned to immutable commits. The accompanying [source and evidence ledger](source-evidence-ledger.json) records file hashes, exact declarations, verification scope, and open hypotheses. The earlier manuscript, *Minimum ancestors and sparse rows in elementary cellular automaton 30*, is preserved unchanged; this document supplements its subject matter. [HIST]

## Abstract

We study the center column of elementary cellular automaton Rule 30 started from exactly one black cell. Several formally verified mechanisms now exclude substantial classes of proposed periodic center histories. The principal unconditional family result in the present support study excludes eventual repetition of every nonempty finite word over the two blocks $A=1\,0^{10}$ and $B=1^3\,0^{17}$, with arbitrary transient. Its proof combines a finite certificate on all fourteen-cell eastern states with a common nonincreasing rank, a cyclic parsing theorem, and the official singleton masked-column obstruction. Separate results give exact parity identities, recurrence of particular western and eastern events, reconstruction of the original western row, and quantitative consequences of repeating an alternating eastern gate.

A second route turns a correctly phased western checkerboard into a long black center run. A patch of width $L$ ending at $-2q$ supplies width $L-7q$ at the center after $9q$ ticks, under the stated size conditions. The exact one-tick ancestry of such patches has width increments $-1,+1,+3$. A finite seed can realize arbitrarily long consecutive $+3$ growth, but the seed depends on the requested length. Exact erosion and a computational compensation segment in the genuine singleton show why counting growth events alone is insufficient. The remaining sufficient occurrence statement is unbounded *net* width, with the distance-to-center cost deducted, along histories belonging to the one fixed singleton. Neither this statement, exclusion of all alternating onsets, nor the full prize proposition has been proved. [MIXED] [PATCH] [GROWTH] [EROSION]

## 1. The exact problem and standards of evidence

Let $u(t,x)\in\{0,1\}$, for $t\in\mathbb N$ and $x\in\mathbb Z$, satisfy

$$
u(t+1,x)=u(t,x-1)\oplus\bigl(u(t,x)\lor u(t,x+1)\bigr),
\qquad
u(0,x)=[x=0].
$$

Here $\oplus$ is addition in $\mathbb F_2$, while $\lor$ is Boolean OR. Write $c(t)=u(t,0)$. The target is

$$
\forall P>0\;\forall T\ge0\;\exists t\ge T,
\qquad c(t+P)\ne c(t).
\tag{1}
$$

The official proposition is `Ruliology.CellularAutomata.Rule30Prize.Problem1`, defined as the failure of eventual periodicity of `center`. Exact initialization, every positive period, and arbitrary transient are part of that proposition. A proof excluding one onset, one center word, or an infinite but incomplete family of words does not establish (1). The official kit already excludes eventual constancy, hence period one. Alternation is the shortest nonconstant candidate clock; excluding all its possible onsets remains unresolved in this work. [KIT]

We distinguish three kinds of statement throughout this manuscript. A **formal result** has a preserved Lean proof and recorded qualification evidence. A **computational control** has a reproducible finite calculation, with its checked horizon and configuration specified. An **open hypothesis** is a proposed universal assertion, even when Lean verifies that it would imply the prize theorem. A formal implication does not certify its unproved antecedent. The historical verification transcripts and the recent support and erosion transcripts are retained separately; preparing this manuscript is an audit and consolidation of those records, not a claim that every historical replay was rerun during manuscript preparation. [QUAL] [EQUAL]

## 2. Parity certificates and the joint-occurrence gap

Put $w(t)=u(t,-2)$, $r(t)=u(t,1)$, $s(t)=u(t,2)$, and $z(t)=[(r(t),s(t))=(0,0)]$. When $c(t+1)=0$, two applications of Rule 30 give

$$
w(t)=c(t+2)\oplus c(t)\oplus(r(t)\lor s(t))
      \oplus(c(t)\lor r(t)).
\tag{2}
$$

On a black-to-white center transition, this simplifies to

$$
c(t+2)=1\oplus w(t)\oplus z(t).
\tag{3}
$$

Thus two black-to-white visits with equal western bits and different eastern vacancy indicators have different center readings two ticks later. If their ages differ by a positive multiple of $P$, telescoping the intervening lag-$P$ comparisons produces a lag-$P$ mismatch. Four observations are unnecessary for this certificate. On an even selection of visits, odd vacancy parity against even western parity also suffices. Requiring all four eastern words is stronger than requiring odd multiplicity of `00`. At white launch phases, the corresponding distinguished eastern word in (2) is `01`. These are exact identities and finite extraction theorems. [PARITY] [OVERLAP]

The singleton certificate below was checked using the official packed-row correctness theorem:

| Age | Eastern pair $+1,+2$ | Western cell $-2$ | Center two ticks later |
|---:|:---:|:---:|:---:|
| 39 | `10` | 0 | 1 |
| 53 | `00` | 1 | 1 |
| 67 | `01` | 1 | 0 |
| 81 | `01` | 0 | 1 |

Every launch in this table is black followed by white. Ages 53 and 67 give $c(55)\ne c(69)$, excluding period 14 for every proposed onset $T\le55$. They make no claim about arbitrary later period-14 onsets. [PARITY]

The recurrence continuation proves that, under hypothetical center period $P>0$ after $T$, for every $a\ge T$ there is

$$
a\le B<2a+7P
$$

such that the four visits $B,B+P,B+2P,B+3P$ have even XOR at site $-2$, and their next center readings are all white. The underlying theorem tracks sliding windows of arbitrary positive length. A separate alternating-clock theorem gives arbitrarily late groups of four consecutive black-phase visits containing every eastern pair. [RECURRENCE] [SQUARE]

The two event statements do not give a common window. The preserved spatially 155-periodic, temporally ten-periodic Rule 30 orbit has an alternating center, eastern squares with odd western parity, and neighboring overlapping nonsquare windows with even western parity. All 1,550 local updates are checked and lifted to a genuine full-line orbit. The exact identity itself enforces this compensation: on a black–white–black segment, $w(t)=z(t)$. Adding more XOR combinations of that identity does not independently force a violation. [TORUS]

There is also a genuine full-line Rule 30 evolution whose center is nonperiodic, whose black ticks are at most six ticks apart, and whose western and vacancy parities agree on every even selection of black visits. Its initial eastern half is white but its western half is unrestricted; it differs from the singleton already at the first center update. This demonstrates the limited observing power of the parity test outside exact singleton ancestry. It is not a counterexample to (1). [OBSERVER]

## 3. What exact ancestry contributes

### 3.1 A complete marked-return classification

Let $A<B$ be successive black center visits, put $g=B-A\ge1$, and write $x_j=u(A,j)$. Suppose the eastern pair at $B$ is `00`, the center at $B+1$ is white, and its value at $B+2$ is $b$. The following older-row conditions are necessary and sufficient:

$$
\begin{aligned}
x_{-g-2}&=b, & x_{-g-1}&=(g-1)\bmod2, & x_{-g}&=0,\\
x_j&=1\quad(-g<j\le g), &&& x_{g+1}\lor x_{g+2}&=1.
\end{aligned}
\tag{4}
$$

In particular,

$$
c(B+2)=u(A,-g-2).
\tag{5}
$$

Peeling eastern white prefixes backward through the intervening white centers forces the solid older black interval. Western reconstruction then identifies the first white at depth $g$, the next bit fixed by the following white center, and the remaining bit controlling (5). Two successive black visits cannot both have eastern `00`. Parameterized finite-seed controls realize both choices of the final output while preserving the marked return. For the singleton, the terminal OR in (4) implies $A\ge g+1$; this inequality alone permits fixed return gaps at arbitrarily late ages. [MARKED] [RETURN-FRONT] [EMPTY-PREIMAGE]

Equation (5) identifies where a new singleton argument could act. It does not show that two older rows must impose incompatible values at the same phase. The finite-seed examples make the distinction concrete: the older controlling bit is free until the full initial ancestry constrains it. [MARKED] [RETURN-FRONT]

### 3.2 The original western row and the finite-collar limitation

For a proposed onset $T$ and period $P>0$, retain the genuine center before $T$ and repeat the next $P$ genuine readings forever. The official realization theorem produces a unique configuration $x$ with that center trace and an initially white eastern ray. It has $x(0)=1$ and

$$
x(-d)=0\qquad(0<d<T+P).
$$

One extra initial black at any larger depth would disqualify this reconstruction as the singleton. Proving such a black for every $T,P$ is still open. [ORIGIN]

The stronger collar theorem constructs a periodic-center completion for every $T\ge0,P>0$ that agrees with the singleton throughout

$$
x\text{'s evolution at }(n,j)=u(n,j)
\qquad\text{whenever }j>n-(T+P).
\tag{6}
$$

Its far-west initial cells are unrestricted. In an unresolved case the theorem does not assert that this completion is different from the singleton: proving that difference is precisely the missing task. Consequently, the nonlinear rule and this whole finite-width ancestry collar cannot alone provide the universal contradiction. The exact initial white ray extending indefinitely west must enter beyond that collar, or another independently sufficient singleton restriction must be used. [COLLAR]

The original-west work already forces black birth cells for several classes. Clocks whose white runs each follow at least nine consecutive black ticks give a black in every original-depth interval of an explicit bounded length. Constant clocks force an eventual checkerboard in the original west. Those conclusions refine reconstruction and location; the underlying period exclusions use earlier official shield and period-one results. The shorter drive `011000` also supplies an exact eastern trigger, but a strictly alternating clock does not contain it. These classes should not be confused with all binary period words. [ORIGINAL-WEST]

## 4. Alternation: solved implications and unsolved recurrence

The western half sees the center through the product $c(t)c(t+1)$. Under strict alternation this effective boundary is white. This gives an independent way to test a proposed tail from the genuine western launch row. It also explains why the alternating case deserves separate treatment despite having the smallest nonconstant period. [WESTERN]

There is a short fully checked birth contradiction for alternation from age one. The genuine initial center readings are `110`. Prescribing the alternating continuation and evolving the originally empty east gives the mask $m=c\lor r$ as `1101011` from age zero. Its windows at ages one and three agree on `101`; disagreement immediately afterward is allowed. The inverse Rule 30 calculation reconstructs original western depths one through four as `0001`. Thus site $-4$ is black at time zero in that proposed reconstruction. This excludes that onset, not every alternating onset. [SHORT]

More generally, choose a black phase $S$ of a proposed alternating tail and let $g(n)$ be the nearest eastern cell on its $n$-th subsequent white phase. For either $e=0$ or $e=1$, if $i<j$ and

$$
g(i+h)=g(j+h)
\qquad\left(0\le h<j+\lfloor S/2\rfloor+e\right),
\tag{7}
$$

then the original reconstruction contains a black cell at depth at most $2(S+2j+e)$. The driven eastern state must be the state obtained through the genuine history; it cannot be reset to white at age $S$. The finite match in (7) need not extend forever. [ALT-RETURN]

The repeating-gate case is proved: an eventually periodic sampled gate forces unbounded western support. The current support study independently checks a quantitative bound. For gate period $p>0$ from sample $K$, a reconstructed black occurs beyond any proposed western support depth $W$, by depth $W+4K+4p$; gluing an independently specified west supported through $W$ therefore fails the alternating center by that many ticks. Eventual repetition of the sequence of three-or-five gate return gaps implies gate periodicity. The actual return-gap order has not been shown to repeat. [GATE] [RESISTANT]

Known controls prevent replacing this missing step with a generic repetition principle. A synthetic Thue–Morse-coded three-or-five gap sequence avoids every match of the required form when started at $S\ge182$. It respects the recorded spacing restrictions; full singleton realizability is not asserted. Width-19 driven strips can follow an arbitrarily long genuine prefix of the empty eastern half driven by alternation, then continue with this repetition-avoiding order after their exterior is freed. A width-44 prefix of that same driven evolution excludes one aligned family at one restart. Its six-cell forcing marker never returns in the relevant phase. These are distinct quantifiers: a rejection at one deep restart does not extend to every restart, while a legal strip continuation does not certify a full singleton continuation. [RESISTANT] [PRIOR-GATE]

There is a western certificate requiring no gate return. Let $L_S(k)=u(S,-k)$, and evolve $L_S$ with a white effective boundary, writing the result as `zrow`. If

$$
\operatorname{zrow}(L_S,2n,1)=0,
\tag{8}
$$

then every exact birth reconstruction using the genuine prelude through $S$ and alternation from $S$ has a black initial cell at a depth

$$
S<d\le S+2n+1.
$$

The proof compares the launch cones with the singleton; assuming all those birth cells white gives a western test value inconsistent with alternation. The universal statement that (8) occurs for every black singleton launch is explicitly named `SingletonWestEscapes` and remains an assumption. The finite search maximum 30 is already refuted: at launch age 124,526 the first even white test occurs at relative tick 32. This finite control rejects that deadline, not eventual escape. [WESTERN] [WEST-CONTROL]

## 5. An infinite family excluded with arbitrary transient

The present unconditional family theorem concerns

$$
A=1\,0^{10},\qquad B=1^3\,0^{17}.
$$

**Formal theorem.** For every nonempty finite word $v$ over the alphabet $\{A,B\}$, the singleton center is not eventually the periodic repetition of $v$, for any transient. This includes arbitrary order, arbitrary numbers of blocks, and arbitrarily long stretches of either block. It does not exclude every binary word of the same physical length. [MIXED]

The certificate works with macros $AA,AB,B$, of lengths 22, 31, and 20. It considers all $2^{14}=16,384$ possible initial eastern strip states and both exterior bits at every elementary tick. A common natural-valued rank never increases across a macro. On a rank-preserving macro path, the entire response $c\lor r$ is fixed by the rank, the macro, and its internal phase. The official ranked-word composition theorem combines these laws. Under a repeated macro word, the natural rank eventually becomes constant, so the mask also becomes periodic. The official singleton masked-column obstruction supplies the contradiction. This last ancestry theorem is the independent input; the argument does not manufacture independence by rewriting (2). [MIXED] [RANKED]

A separate cyclic parsing theorem extends the macro family to all block words. If the cyclic word contains $B$, rotate just after one occurrence of $B$, then parse stretches into pairs $AA$, ending with either $B$ or $AB$. If the word contains only $A$, double the period and parse it entirely as $AA$. Rotation and doubling preserve eventual periodicity and allow arbitrary original onset. [PARSING]

The independent finite audit checks 2,633,559 endpoint edges, 62,656 rank-preserving edges, and 1,105 initial-state/macro pairs with a rank-preserving path. The final certificate uses fourteen ranks. No rank-increasing edge or ambiguous white-phase response remains. The validator builds updates cell by cell and uses forward reachability followed by backward pruning, independently of the generator's strongly connected component calculation. The finite audit is additional computational evidence; the concrete certificate, soundness argument, composition, and final family theorem also passed Lean qualification. [MIXED-AUDIT] [QUAL]

Pure $A$ and pure $B$ already follow from official grammar and long-white-run results. The common certificate supplies the bridge for arbitrary mixtures. The inspected original-west and phase-cover criteria require black runs of at least nine, whereas these words have black runs of one or three. This is a comparison with the inspected sources, not a historical priority claim. [SUPPORT]

## 6. Checkerboard propagation and the correct occurrence target

Suppose a row agrees with the checkerboard that is black at even sites on a western interval ending in black. The endpoint remains black independently of its eastern exterior. After nine black ticks, the official nonlinear shield supplies the next two eastern checkerboard cells. In nine ticks the western boundary loses nine cells and the eastern boundary gains two, for a net width cost of seven. [PATCH]

In width notation, let a patch at age $a$ satisfy

$$
u(a,-2q-k)=[k\text{ is even}]
\qquad (0\le k<L),\qquad q\ge1.
\tag{9}
$$

If $L\ge N+7q$ with $N\ge2$, after $9q$ ticks a patch of width at least $N$ ends at the center. It forces at least $N$ consecutive black center readings. The precise formal interval version begins with $[-9q-M,-2q]$ and gives black center at every age from $a+9q$ through $a+9q+M$, inclusive. Thus the relevant quantity is width minus $7q$, not width alone. [PATCH]

For the singleton the official kit supplies white center readings arbitrarily late, including one in each $[A,2A]$ for $A\ge1$. Arbitrarily long black runs would contradict every proposed eventual period: take a black run long enough to contain a full period after the proposed onset, then compare its residue classes with a later white reading. The formal patch-to-prize implication is preserved, and the earlier black-run route is already recognized in the research. [PATCH] [CENTER-RUNS]

The sufficient open occurrence statement is therefore

$$
\forall N\ge2\;\exists a,q,L:\quad q\ge1,\quad
L-7q\ge N,\quad\text{and (9) holds in the exact singleton.}
\tag{10}
$$

Arbitrarily wide correctly phased patches at the fixed endpoint $-2$ would suffice. Increasing width while moving the patch away from the center may not increase the useful excess. Phase matters as well: the stationary infinite checkerboard black at odd sites has a permanently white center. Conversely, a checkerboard black at even sites has a permanently black center; the singleton's recurrent whites are essential to the final contradiction. [PATCH] [PATCH-CONTROLS]

Known settled left-diagonal statements fix the diagonal index and then wait for sufficiently large time. The indices needed for (9) move with the proposed patch and its age. No uniform statement allowing that exchange of quantifiers has been proved. The official implication `D_black_after_white` also gives opposite colors two diagonals apart, creating defects rather than automatically assembling a long checkerboard. This limits that particular inference; it does not rule out large patches in the evolving interior. [SUPPORT] [DIAGONALS]

At a fixed western distance, unbounded correctly phased patch widths and unbounded black center runs imply one another up to fixed additive width losses, using forward propagation and the reverse black triangle. Hence this route seeks a stronger property than nonperiodicity alone. It should be pursued as a sufficient mechanism, not as a consequence already supplied by the desired aperiodicity. [PATCH] [CENTER-RUNS]

## 7. Exact growth, erosion, and compensation

For a black endpoint $r$, let its exact width $w$ count alternating cells read westward, with the next cell failing alternation. The one-tick ancestry classification is exhaustive once the new width is at least four. The gate words below are old-row spatial words, read west to east. [GROWTH]

| Old bits at new endpoint $r,r+1$ | Required old condition | Parent endpoint | Width change |
|:---:|:---|:---:|---:|
| `1*` | Parent endpoint black | $r$ | $-1$ |
| `00` | `100` on $r-1,\ldots,r+1$ | $r-2$ | $+1$ |
| `01` | `10001` on $r-3,\ldots,r+1$ | $r-4$ | $+3$ |

A two-site gain prevents another immediate gain. Both gain types need `10` immediately east of their parent; following the small gain the new eastern pair has the form $(z,z\lor h)$, which cannot be `10`. The formal singleton budget is

$$
w\le3+3\,\operatorname{fourCount}+\operatorname{blocked}
\le4+3\,\operatorname{fourCount},
\tag{11}
$$

for western endpoints $r\le-2$, where `blocked` is zero or one and the backward count stops below width four. This is a necessary growth budget. It gives no lower bound on retained width from the number of large gains. [GROWTH]

The genuine singleton has the following Lean-checked episode:

| Age | Endpoint | Exact width | Gate used next |
|---:|---:|---:|:---:|
| 5140 | $-16$ | 2 | `10001` |
| 5141 | $-12$ | 5 | `10001` |
| 5142 | $-8$ | 8 | `10001` |
| 5143 | $-4$ | 11 | `100` |
| 5144 | $-2$ | 12 | — |

The final patch forces five black center readings at ages 5153 through 5157. Its continuously carried western edge lies on $t-5157$, and the alternating continuation breaks at age 5159. More generally every carried singleton patch on a fixed right-moving ray with index at least two is eventually interrupted: the official diagonal clocks make the first two cells white at suitable multiples of $2^j$. This rules out requiring one immortal carried patch. It leaves open unbounded peaks attained by different finite episodes. [EXAMPLE] [RAY]

There is an all-length finite-seed construction. For every $H>0$, a seed supported on $[-2-4H,-H]$ has exact widths $2+3k$, at endpoints $-2-4H+4k$, for all $0\le k\le H$. It reaches width $3H+2$ at $-2$. The construction prepares inverse prefixes with a two-state suffix closure, so this is an induction theorem, not numerical extrapolation. The seed depends on $H$ and is not the centered singleton. The singleton's six rightmost bits have an eight-step cycle that forbids four alternating cells at its moving site $t-2$; the reservoir construction therefore cannot simply be placed at that singleton boundary. Transplanting its whole sufficient finite word into a row also supplies a long white center run, another unproved unbounded occurrence demand for the singleton. [RESERVOIR] [WALL] [TRANSPLANT]

The new erosion addendum states two exact corollaries. First, if any Rule 30 row has exact width $w$ at endpoint $r$ at age $t$, then at that same endpoint the exact width at $t+k$ is $w-k$, for every $0\le k\le w$. The proof iterates the black-endpoint hold equivalence; the eastern exterior is arbitrary. Second, applying this to the reservoir gives, for every $H>0$, a finite seed with the complete growth chain above and exact width four at site $-2$ at time $4H-2$. No equality `fourCount = H` is claimed. These theorems refute automatic retention of large attained width at arbitrary later times. They do not refute unbounded singleton peak widths. [EROSION]

A further finite computational control belongs to the actual singleton. Between age 29,829 at endpoint $-18$ and age 29,843 at endpoint $-4$, one valid ancestry segment has width four at both ends and width at least four throughout. It contains two four-site gains, three two-site gains, and nine holds, so its net change is

$$
3\cdot2+3-9=0.
$$

Both endpoints also have eastern pair `10`, the same ray index $j=t-r+w-1=29850$, and the same radius-three neighborhood. Their common word on offsets $[-4,+3]$ is `00101100`; the first differences occur at offsets $-5$ and $+4$. A potential depending only on width, this ray index, and that local neighborhood cannot be nondecreasing on every actual ancestry edge while strictly increasing at every four-site gain. The checked return would require a strict increase between identical potential arguments. This excludes that class of potentials, not larger neighborhoods, additional history, or potentials permitting losses. The segment is not an indefinitely repeatable spacetime loop. The computation uses both a separately oriented packed singleton update and a scalar truth-table cone check; it is not an additional Lean theorem. [COMPENSATION] [LOCAL-RETURN]

### The exact net-surplus obligation

Along a finite ancestry episode, let $b$ be its initial width, $F$ the number of four-site gains, $G$ the number of two-site gains, and $H_0$ the number of holds. Summing the proved width increments gives the ordinary integer identity

$$
w_{\mathrm{end}}=b+3F+G-H_0.
\tag{12}
$$

If its endpoint is $-2q$, the useful final excess for (10) is

$$
\mathcal S=b+3F+G-H_0-7q.
\tag{13}
$$

This bookkeeping is a consequence of the one-step laws, not a new occurrence theorem. A sufficient missing result is that such excesses are unbounded on valid histories of the exact singleton ending at negative even sites. At fixed endpoint $-2$, this asks for unbounded peak values of $b+3F+G-H_0$. Different episodes may realize different peaks and later die. Equation (11), arbitrarily many gains in seeds chosen separately for each $H$, and loss-free local potential guesses do not establish that assertion. An independent ancestry constraint must bound compensation where the peak is formed, or supply another mechanism for center disagreement. [GROWTH] [PATCH] [EROSION] [LOCAL-RETURN]

## 8. Negative controls that every universal argument must respect

The support release reproduces all eight requested controls, with the original source identities, finite calculations, fresh qualification copies where required, standalone replay, and axiom-audit records distinguished in its evidence ledger. These controls have different hypotheses and should not be merged into a generic counterexample class. [CONTROLS]

| Preserved control | What is established | Restriction on its use |
|---|---|---|
| Period-36 permanent cancellation | Periodic tile, defect examples, and the universal `EtherFork.masked` result | Not the exact singleton |
| Spatially periodic separation of the two windows | A full Rule 30 orbit of spatial period 155 and temporal period ten separates squares from even western parity indefinitely | Infinite spatial support |
| Singleton ages 16, 37, 58, 79 | Eastern pairs `01,00,11,10`, western bits `1,1,0,0` | Exact finite singleton observations |
| Compensation at ages 292–295 | Eastern pairs `00,01,11,10`, western bits `0,1,0,0`; compared center readings agree | Exact finite singleton observations |
| Competing 68-tick alternating loops | Two legal loops with their common narrow eastern projections | Driven strips; exterior inputs are controlled |
| Four-site arbitrary information | Arbitrary payload transmission with the recorded local dynamics | The construction controls the exterior at site five |
| Finite-shadow ancestry | Universal preserved shadow theorem and an independent instance | Finite retained information does not specify the whole seed |
| Rule 150 singleton | Recursive and puncture controls, plus finite comparison checks | A different local rule; it tests whether nonlinearity is actually used |

The new growth and erosion controls extend this discipline. Genuine arbitrary seeds test claims intended for every finite seed; spatially periodic histories test local orbit claims; driven strips test what a bounded observation and unconstrained exterior can imply; actual singleton segments test proposed singleton invariants within their finite scope. None licenses a change of initialization in (1). [CONTROLS] [EROSION]

## 9. Qualification, reproducibility, and interpretation

The combined support source has SHA-256 `62a0ae0fcb66100fd39c90ab925896f124b3b71f9eef7141e75b467e4b3919b2`. On Lean 4.35.0 it passed the unmodified official partial-claim checker, standalone `leanchecker`, and transitive axiom auditing on kit revisions `6289b3b984d26df4885564eced98164cad388bd2` and `c8d7315957ec96a071e047e0a793c3cdb93acd54`. Both runs checked twelve selected headlines and 9,260 local declarations, including generated data and helpers. These are verification workload counts, not counts of independent mathematical contributions. The permitted dependency union was `propext`, `Classical.choice`, and `Quot.sound`. [QUAL]

The erosion source has SHA-256 `6484d2f6d4b5fb3f33e77d0909cd790815107cdfa1c63f986ff83c94dd7fce27`. Its two headline theorems and all 191 local declarations passed the same kinds of checks on those two kit revisions, with axiom union `propext`, `Quot.sound`. The checkerboard propagation and original growth studies have separate archived replays against revisions `5fb591588cfa869bfdc47946799b5ddd70a903d1` and `c8d7315957ec96a071e047e0a793c3cdb93acd54`. Their exact source and log hashes are recorded in the accompanying ledger. [EQUAL] [PATCH-LOG] [GROWTH-LOG]

These are separate checkouts and replay directories on one host, using the available dependency cache. No independent-machine replication is claimed. The support and erosion complete-claim negative controls rejected `problem1` and verified no prize target. An official partial-claim pass establishes the declared partial statements; it is not an accepted complete prize proof or an official prize submission. No complete submission is reported by these studies. [QUAL] [EQUAL]

The complete support workflows took approximately 878 and 887 seconds and peaked near 1.274 million KiB resident memory. The recorded isolated certificate-core compilation took 235.09 seconds. This exceeds the inspected official catalog's one-minute certificate-build budget, so mathematical qualification here is not a claim that the family certificate has been accepted into that catalog. Historical priority, rankings, prize entitlement, and contribution totals are not established by this manuscript. [SUPPORT]

For replay, use the pinned toolchain and the existing study scripts; their local manifests are preserved:

```sh
cd studies/rule30-041-support
bash replay.sh /absolute/path/to/Rule30PrizeKit
python3 generate_mixed_clock.py --check
python3 audit_mixed_clock.py

cd ../rule30-041-erosion
python3 assemble.py
bash replay.sh /absolute/path/to/Rule30PrizeKit

cd computational-control
python3 verify_compensation.py
python3 verify_local_return.py
```

The corresponding `replay.sh` scripts in `rule30-040/western-checkerboard` and `rule30-040/checkerboard-growth` reproduce their archived packages. Each formal study has its own cryptographic manifest; the present manuscript ledger supplements rather than replaces them. [SUPPORT] [EROSION] [PATCH] [GROWTH]

## 10. What a complete next result must establish

There are concrete sufficient targets, each with a different missing input. For arbitrary periods, an independent same-phase parity collision could supply (1), but separate recurrence and the exact identity do not force it. For alternation, the western escape statement (8), or a genuine-history match at the threshold (7) for every onset, would force the required birth contradiction. For the checkerboard route, the singleton net-surplus statement (10)–(13) would produce arbitrarily long black center runs and then (1). The mixed A/B theorem has already discharged its complete family obligation without either universal occurrence claim. [PARITY] [WESTERN] [ALT-RETURN] [PATCH] [MIXED]

The next research step must supply information not contained in the present identities and local classifications: a property of the full singleton ancestry that survives unbounded depth, or a proof that useful peak growth occurs despite the verified compensation mechanisms. There is no established passage from finitely many successful examples to that quantified assertion. The exact prize target and all unresolved hypotheses remain explicitly open in the source and evidence ledger.

## Later work outside this snapshot

An enlargement of the excluded block alphabet using additional long-black/long-white blocks is under investigation. Its reset, composition, and cyclic-parsing obligations are outside the qualified results of this version. It is not included in the verified claim list or used in any conclusion above. A subsequent revision must supply its exact theorem statement and qualification evidence before changing that status.

## Immutable sources

The short reference keys are also source IDs in `source-evidence-ledger.json`. Every linked source below uses a fixed commit, and the ledger includes the companion proofs and evidence needed to check the summarized claims.

[HIST]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-005/manuscript.md
[KIT]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30Prize.lean
[PARITY]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/empty-parity/EmptyWindows.lean
[OVERLAP]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/overlap/JointTiming.lean
[RECURRENCE]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/recurrence/WhitePhaseParity.lean
[SQUARE]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/recurrence/AlternatingSquare.lean
[TORUS]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/recurrence/PeriodTenControl.lean
[OBSERVER]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/empty-parity/RestrictedObserver.lean
[MARKED]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/empty-parity/MarkedReturn.lean
[RETURN-FRONT]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/empty-parity/ReturnFront.lean
[EMPTY-PREIMAGE]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/empty-parity/EmptyPreimage.lean
[ORIGIN]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/original-west/Origin.lean
[COLLAR]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/period-witnesses/WesternWitness.lean
[ORIGINAL-WEST]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/original-west/README.md
[SHORT]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/original-west/ShortReturn.lean
[ALT-RETURN]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/original-west/Alternating.lean
[PRIOR-GATE]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/original-west/PriorGate.lean
[RESISTANT]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/resistant-east/README.md
[WESTERN]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/WesternBirth.lean
[GATE]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/GateDeadline.lean
[WEST-CONTROL]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/evidence/western-deadline-control.json
[MIXED]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/MixedClockFinal.lean
[RANKED]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30RankedWords.lean
[PARSING]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/CyclicParsing.lean
[MIXED-AUDIT]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/evidence/mixed-independent-audit.json
[SUPPORT]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/README.md
[PATCH]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/western-checkerboard/Patch.lean
[PATCH-CONTROLS]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/western-checkerboard/Controls.lean
[CENTER-RUNS]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean
[DIAGONALS]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean
[GROWTH]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Growth.lean
[EXAMPLE]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Example.lean
[RAY]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Ray.lean
[RESERVOIR]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Reservoir.lean
[WALL]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Wall.lean
[TRANSPLANT]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Transplant.lean
[EROSION]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-erosion/README.md
[COMPENSATION]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-erosion/computational-control/compensation_verified.json
[LOCAL-RETURN]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-erosion/computational-control/local_state_return_verified.json
[CONTROLS]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/evidence/negative-controls.json
[QUAL]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-support/evidence/qualification.json
[EQUAL]: https://github.com/Bropdrop/AI-Discovery/blob/06816bd9b125a8a29c1d00a6f696f4286b43d839/studies/rule30-041-erosion/evidence/summary.json
[PATCH-LOG]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/western-checkerboard/evidence/official-c8d7315.log
[GROWTH-LOG]: https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/evidence/official-c8d7315.log
