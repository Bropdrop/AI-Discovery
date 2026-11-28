# RULE30-006 addendum — What can a periodic center force at the first right-hand site?

Wolfram Prize Problem 1 remains unresolved. We obtain an exact test at one spatial boundary for an entire proposed center history and an independently known initial left half. It couples consecutive white runs, even across period boundaries. The test can exclude candidates for the actual singleton. We also prove its limitation for **every mixed eventually periodic candidate** when the west can be chosen freely. Throughout, site +2 is a free time-dependent input only in the explicitly designated strip model. [Lean source](Transfer.lean)

## The exact test

Use 0 for white and 1 for black. At any proposed starting age $T$, fix the row strictly left of the center to its actual singleton values. Check separately that the proposed initial center bit equals the actual one. Given the whole proposed center $b$, evolve that left half with $b$ as its boundary. Let $l_t$ be the resulting cell at position $-1$. The computed quantity $w_t=b_{t+1}\oplus l_t$ is the required right bit at a white tick. It depends on the supplied left initial data. The counterexamples with an ambiguous left half in RULE30-006 remain valid.

There exist histories $r,q$ at sites +1 and +2 satisfying both cellular updates at sites 0 and +1 at **all** ticks precisely when the following conditions hold.

1. At every black tick, $l_t=1-b_{t+1}$.
2. In every consecutive white run of length $n$, the required bits have the form $0^h1^{n-h}$ for some $0\le h\le n$. This includes a constant run of either color in the right bits.
3. At every occurrence of the center word $010$, the two outer white ticks cannot both require right bit 1. Equivalently, a white run ending with required bit 1 forces the next white run to begin with required bit 0 if exactly one black tick separates them. Use this rule across boundaries between successive copies of a period as well.

**Necessity.** At a black center, the center update ignores its right input. At a white center the update gives $r_t=w_t$. Whenever $r_t=1$, the update at site +1 forces $r_{t+1}=1-b_t$. A black right bit thus stays black while the center is white. If the intervening tick is black it forces the next right bit to zero. In two phase-aligned white runs, either neighbor's discrepancy has support on at most one interval. The right discrepancy is the exclusive OR of two threshold words. Equality of the next center bits identifies the left and right discrepancies at each white tick. This proves a synchronization constraint for any compared period blocks.

**Sufficiency at this depth.** Put $r_t=w_t$ when the center is white. On a black tick choose $r_t=1$ exactly when the preceding tick was white with required bit 1, taking $r_0=0$ if the first tick is black. Conditions 2 and 3 imply $r_t=1\Rightarrow r_{t+1}=1-b_t$, including at the endpoints of runs. Take $q_t=b_t\oplus r_{t+1}$. This supplies both updates. No choice of $q$ here enforces the update at site +2. The equivalence and its specialization to the genuine singleton are kernel-checked in `strip_iff_links`, `boundary_iff`, `run_threshold`, and `singleton_all_links`.

## A cross-period rejection using the actual singleton west

At age 2 the singleton has black cells at $-2,-1,2$. Allow every site on the positive side to vary, and try the period-three candidate $001001\ldots$ from this age. Over its first four transitions, its black tick passes the shield test and the initial white run passes monotonicity. The required right bits on ticks $0,1,3$ are $1,1,1$. White ticks 1 and 3 straddle the period boundary with a black tick between them. The update forces the right bit on tick 3 to be 0. Thus even a free exterior cannot supply the proposed fifth reading. The prefix $0010$ really is attainable with the same west by putting a single black cell at +1 on the right. It continues $00101$. This rejects this phase and age. The period-three case with arbitrary transient remains outside this example. At age zero the parallel same-run example $11000$ fails because it requires $1,0$ on consecutive white ticks. The complete length-five language when only the singleton west is fixed is exactly $\{11001,11011\}$. [Exact example proofs](Transfer.lean) · [Independent controls](evidence/controls.json)

## An infinite counterexample family, covering every mixed period

Let $b$ be any center candidate periodic with period $P>0$ after $T$, with both colors in that tail. It has a rising edge $b_A=0,b_{A+1}=1$ after $T$. On the white phases $A+4Pk$, prescribe **any** binary stream $e_k$ as the right bit. Prescribe 0 on every other white tick. These selected ticks end white runs and are separated by more than two ticks, so both white-run rules hold forever, including across period boundaries. Set $l_t=b_{t+1}\oplus(b_t\lor w_t)$, taking the unspecified black-phase $w_t$ to be 0. This supplies the black-phase rule too.

The left side can be an actual driven west, with one initial configuration for all time. Start with temporal columns $C_0=b,C_1=l$, and define
$$
C_{j+2}(t)=C_{j+1}(t+1)\oplus(C_{j+1}(t)\lor C_j(t)).
$$
Set the initial site $-j$ to $C_j(0)$. Induction on time gives the exact prescribed spacetime on the west, at every depth simultaneously. Combining this with the strip test gives infinitely many options even when the full driven west and both updates are enforced. The unreconstructed exterior starts at site +2. The construction makes no claim that these initial wests equal a singleton row. [Universal theorem and reconstruction](Transfer.lean)

**How much information can the strip hide?** For center $0101\ldots$, put one free bit at each time $4k$. Against any countable catalogue of competing mask streams, choose each free bit to disagree with one catalogue member there. The assignment $k\mapsto k-2^{\lfloor\log_2 k\rfloor}$ revisits each catalogue index arbitrarily late. All initial wests white sufficiently far to the left can be encoded by natural numbers using their finitely many negative black sites. Under this alternating driver each determines a unique mask on white ticks. Hence there is a *single* strip spacetime with alternating center whose mask disagrees arbitrarily late with the driven prediction of **every** left-bounded initial west. In particular its own initial west has black cells arbitrarily far left. This diagonal example puts a precise limit on using mask complexity itself as a contradiction. It neither exhibits nor rules out a periodic center for a left-bounded nonzero Rule 30 evolution on the whole line. Earlier genuine whole-line periodic-center cancellation examples and their finite shadows are retained. [RULE30-003 controls](../rule30-003/README.md) · [Diagonal theorem](Transfer.lean)

## An independent bound on center continuations at a fixed west

For any specified initial nonpositive half, even allowing an infinite arbitrary right side, at most $C_n$ different words of the **next** $n$ center bits are possible, where
$$
C_0=1,\qquad C_1=2,\qquad C_2=4,\qquad C_{n+3}=C_{n+2}+C_n.
$$
The current center is already fixed. At a black center there is only one successor west, irrespective of the right bit. At a white center, the branch $r_t=0$ uses one step. On the branch $r_t=1$, the next right bit is 1 and the following right bit is $1-b_{t+1}$. The next three center outputs and the entire west after those updates are fixed. Induction gives a computable covering list, with the stated size bound, containing all realizable words. Starting two copies with the same west and observing the same center prefix fixes their entire west at the end of that prefix. Thus at most five of eight three-bit continuations survive after any shared prefix. At growth rate $O(1.466^n)$ this limits words even without a population or support restriction on the east. The recurrence gives an upper bound and need not be optimal.

If the actual center repeats with period $P$ after $T$, the **same** future word must belong to the covers computed from the singleton wests at **all** period-aligned ages. This is a center-only obstruction at every horizon. Small cardinality of each cover gives no bound forcing their intersection to be empty. The earlier RULE30-004 polynomial counting bound uses an additional upper bound on total population. [Cover and phase-intersection proofs](Transfer.lean)

## The missing mathematical implication

For the singleton, $s(i)=\mathrm{cell}(T,i)$ is fixed. Every actual periodic tail must pass the three strip rules with this particular driven left side, at every tick. A theorem that every mixed periodic proposal matching the initial reading and this west eventually fails one of those rules would suffice for Problem 1. It would even exclude arbitrary right completions of that west. The free-slot proof rules out deriving this solely from periodicity, the local rules and left-permutivity with a freely chosen west. It does not decide whether the stronger fixed-west assertion is true. Another sufficient route is to prove that any fixed-west proposal that survives the strip necessarily forces a deeper right-hand bit incompatible with the *actual* east. The all-budget paired theorem by itself supplies neither implication. Its representatives matching center windows can disagree with the true west.

The finite controls separately test every projected word up to five ticks against a two-state right-boundary automaton. They also test the only period proposal agreeing with the first $P$ actual bits for $T=0,1,2,3$ and $P=2,3,5,7$. All sixteen fail the black-phase condition in that diagnostic. These examples cover only the listed ages and periods. The counterexample for *every* mixed period is proved by construction and makes no use of enumeration.

## Prior work and reproducibility

Jen's adjacent-column theorem, the kit's `Rule30Coupled` black/white laws, `Rule30DrivenLeft` and the monotone right neighbor in a white run are prior work. The registry already contains universal black-phase escape as a sufficient condition, stronger full-right restrictions for period two, and uniform exclusions of specific run languages at unbounded periods. We therefore leave existing white-run length estimates and period-two classifications as prior results. The exact free-site-2 projection, the fixed-west finite-word cover and the free-rising-slot construction are the contributions of this addendum relative to our preceding study. We have not established historical priority. [Registry review with author attribution](evidence/prior-work.json) · [Official kit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/5fb591588cfa869bfdc47946799b5ddd70a903d1) · [Jen, 1986](https://doi.org/10.1007/BF01010579)

David Boyd (Bropdrop / The Wolfpack) specified the objectives, supplied the research baseline and directed the investigation. OpenAI Codex developed the addendum's mathematical arguments, Lean code, control computations and preservation records. Both checker replays use independent kit checkouts on the same machine and share the pinned Lean 4.35.0 installation. The computational controls use Python. The local official checker runs in partial mode. No prize target is discharged.

```sh
sha256sum -c SHA256SUMS
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git /tmp/rule30-transfer-kit
git -C /tmp/rule30-transfer-kit checkout --detach 5fb591588cfa869bfdc47946799b5ddd70a903d1
./replay.sh /tmp/rule30-transfer-kit
```

[Primary replay](evidence/replay-primary.log) · [Separate checkout replay](evidence/replay-independent.log) · [Preceding all-budget theorem](../rule30-006/README.md)
