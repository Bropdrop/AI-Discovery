# RULE30-041: parity collision and mixed center clocks

**Problem 1 remains open.** This study excludes every eventually repeating
nonempty finite arrangement of `A = 1 0^10` and `B = 1^3 0^17` from the
exact singleton center, for every transient. The combined proof passed
official partial checking, standalone kernel replay, and transitive
axiom auditing on two pinned official-kit checkouts on the same host.
It also preserves the earlier parity controls and a conditional western
birth-cell certificate. No complete prize claim or official submission
is made.

The preserved research baseline is commit
`e371d3e4e456fe1e2294e522409e0786443f0cd0` of
[draft PR #15](https://github.com/Bropdrop/AI-Discovery/pull/15).
This study was developed separately, without changing earlier studies.

## Exact open obligation

For the centered singleton let `c(t) = u(t,0)`, `w(t) = u(t,-2)`, and let
`z(t)` indicate that the eastern pair at sites `+1,+2` is `00`. At a black
center tick followed by white, Rule 30 gives

\[
c(t+2)=1\mathbin\oplus w(t)\mathbin\oplus z(t).
\]

Consequently, two same-phase visits with equal western bits and different
vacancy indicators contradict agreement of the center two ticks later.
This identity does not independently force such visits. Taking more even
XOR combinations of this identity does not resolve that dependence.

The prior work already verifies the singleton witness at ages 53 and 67,
which excludes period 14 for every onset through age 55. It also proves
the exact marked-return reconstruction and exhibits genuine Rule 30
controls that preserve the parity agreement. Those statements remain
partial: none forces the required collision for every positive period
and arbitrary onset. See
[joint timing](../rule30-040/overlap/JointTiming.lean) and
[the recurrence study](../rule30-040/recurrence/).

## An infinite family of excluded center words

Write the two physical center blocks as

\[
A=1\,0^{10},\qquad B=1^3\,0^{17}.
\]

Their lengths are 11 and 20. The finite certificate treats the three
macros `AA`, `AB`, and `B`, of lengths 22, 31, and 20. Its exact
headline excludes eventual repetition of **every nonempty finite
concatenation of these macros**, with no bound on the number of macros
and no restriction on the transient. A Lean-checked cyclic
parsing theorem extends this exclusion to every nonempty finite word
over the two blocks `A,B`.
This is a family of center words;
it does not exclude every binary word having any one of these lengths.

The pure `A` and pure `B` clocks already follow from the official kit's
`Rule30GrammarRuns` and `Rule30White17Runs`, respectively. The candidate
contribution is the common certificate for arbitrary cyclic mixtures,
including arbitrarily long stretches of either block. The baseline's
newer `original-west` and `period-witnesses` block criteria use runs of at
least nine black ticks and therefore do not apply here: the black runs
in these mixed words have lengths one or three. This comparison identifies
the scope relative to the inspected sources; it does not establish
historical priority.

The calculation considers all `2^14 = 16,384` possible eastern strip
states at a restart, and both possible exterior inputs at every tick.
It therefore imposes no invented reset of the eastern half and no
assumption about random or independent bits.

The graph certificate has a natural-valued rank that never increases
along a macro. If a macro preserves rank, the entire masked response
`c(t) OR u(t,1)` is fixed by the rank, the macro, and the phase within it.
The official kit's `Rule30RankedWords` proves that these laws compose.
On any hypothesized periodic concatenation, a nonincreasing natural rank
eventually becomes constant. The masked response would then be
periodic alongside the center, contradicting the official singleton
masked-column obstruction.

This uses the official ancestry theorem at the final step. It does not
infer independence from the parity identity, and it does not assert that
every finite Rule 30 seed has this singleton obstruction.

### Independent finite audit

The independent validator constructs each transition cell by cell and
uses forward reachability followed by backward pruning to paths ending
at the initial rank. It does not use the generator's strongly connected
component algorithm or its propagation of accumulated output masks.

| Check | Original graph certificate | Compressed certificate |
|---|---:|---:|
| Initial strip states | 16,384 | 16,384 |
| Macros | 3 | 3 |
| Distinct ranks | 16,004 | 14 |
| Macro endpoint edges | 2,633,559 | 2,633,559 |
| Rank-preserving edges | 62,656 | 62,656 |
| Initial-state/macro pairs with a rank-preserving path | 1,105 | 1,105 |
| Rank-increasing edges | 0 | 0 |
| Ambiguous white-phase responses at equal rank | 0 | 0 |

The finite audit is computational evidence. The concrete Lean checks,
their soundness proof, and the standalone kernel replays were also
completed, as recorded below.

`audit_mixed_clock.py` additionally exports the exact ranks and response
bits from the final Lean source and feeds them to `audit_mixed_clock.cpp`.
This checks the final reassignment of states outside the first macro
image to the top rank, as well as the original compressed certificate.
The final data again has 62,656 rank-preserving edges and 1,105 initial
state/macro pairs with a rank-preserving path. Its result is preserved in
`evidence/mixed-independent-audit.json`.

The cyclic parsing argument is independent of the numeric certificate.
If a cyclic block word contains `B`, rotate immediately after one `B` and
parse each stretch ending in `B` into pairs `AA`, followed by either `B`
or `AB`. For an all-`A` word, repeat the period twice and parse it into
`AA`. Rotation and doubling preserve eventual periodicity with arbitrary
onset. `CyclicParsing.lean` proves the implication for arbitrary Boolean
blocks, explicitly assuming the macro-family exclusion.

## Alternating-clock cross-checks

`GateDeadline.lean` gives a direct proof of a quantitative consequence of
the existing gate-period argument. If the sampled eastern gate is
periodic with positive period `p` from sample `K`, and an independently
specified western row is white beyond depth `W`, its glued center must
disagree with the alternating clock at some tick

\[
1\le d\le W+4K+4p.
\]

The companion theorem finds a black cell of the uniquely reconstructed
western row at depth between `W+1` and `W+4K+4p`. There is no finite-support
assumption on the eastern half. The baseline's
[eastern-support study](../rule30-040/eastern-support/) already establishes
the relevant bounded-gap and localization conclusions. These direct
proofs are cross-checks, not a newly solved family.

The latest baseline additionally proves that an eventually repeating
sequence of choices between return gaps three and five forces gate
periodicity. It does not prove that the genuine sequence repeats.
Its six-cell marker at tick 293 never returns at later odd ticks, and its
same-row equality of sites `+6` and `-7` does not extend to `+7` and `-8`.
See [resistant-east](../rule30-040/resistant-east/).

`Controls.lean` independently verifies three useful boundaries:

* A row with black sites `-2,-1,0` and otherwise white has center word
  `1010100` through tick 6. A universal failure bound `W+2` for every
  finite eastern start is therefore false: here `W=2`, and the first
  failure is tick 6.
* The genuine empty-driven gate has ten consecutive gaps of length five
  between two specified gaps of length three. A proposed universal odd
  count for such intervening gaps is false.
* At physical tick 303 of the orbit glued from the empty driven east and
  its exact western reconstruction, sites `+6` and `-7` are white,
  whereas `+7` is black and `-8` is white. This is an independent replay
  of the now-published baseline control, not a new singleton result.

### A western test that does not require gate returns

`WesternBirth.lean` proves a conditional certificate using only the
genuine singleton launch row on the west. Let `L_S(k) = u(S,-k)` and let
`zrow` evolve it with a white boundary at depth zero. If

\[
\operatorname{zrow}(L_S,2n,1)=0,
\]

then every exact birth reconstruction with the genuine center prelude
through `S`, the originally white eastern ray, and a black-first
alternating center from `S` has an original black site at depth

\[
S<d\le S+2n+1.
\]

Assuming all those original sites were white would make the two launch
rows agree on the whole cone needed by the western test. But an
alternating center requires a black nearest western cell at every even
relative tick. The observed white test value contradicts that requirement.
This avoids any hypothesis of an eastern gate return. It does not prove
that the test eventually becomes white at every singleton launch age.
The file explicitly names that universal statement
`SingletonWestEscapes` as a hypothesis, not as a proved theorem.

The first finite search through launch age 100,000 had found a maximum
even failure tick of 30. That maximum cannot be extrapolated: at the
genuine black singleton launch age **124,526**, every even test through
tick 30 is black and the first even white test is at tick **32**.
`western_deadline_control.py` reproduces the row in both bit orientations
and compares packed western evolution with a scalar truth-table update.
This is finite computational evidence, recorded separately in
`evidence/western-deadline-control.json`. It refutes a uniform deadline of
30, not eventual escape or every possible bound for a black birth cell.

### The proposed checkerboard route

The preserved RULE30-005 theorem `all_black_runs_suffice` already proves
the full prize target from arbitrarily long black center runs. The new
propagation route suggested during this investigation asks for spatial
checkerboards before they reach the center. The useful occurrence target
is: for every `N >= 2`, find `a,q,L` with

\[
q\ge1,\qquad L\ge N+7q,\qquad
u(a,-2q-k)=[k\text{ is even}]\quad(0\le k<L).
\]

The published [western patch proof](https://github.com/Bropdrop/AI-Discovery/blob/c8ada6749107e409606e3186b209a27cbf45bc2a/studies/rule30-040/western-checkerboard/Patch.lean)
gives the sharper propagation bound used here. Each nine-tick advance
loses nine cells on the western side and adds two on the eastern side,
so the net width cost is seven. After `q` advances, at age `a+9q`, a
checkerboard of width `L-7q` ends at the center and forces that many
consecutive black center readings. This improves the conservative
`L-9q+1` bound from the initial version of this research note. A
checkerboard of the opposite phase is not sufficient for black
center readings: the infinite stationary checkerboard with black odd
sites has a permanently white center.

No occurrence theorem establishing this target was found. The settled
left-diagonal results fix a diagonal index and then wait for large time;
the required band here has indices growing with time. Moreover,
`D_black_after_white` supplies permanent checkerboard defects two
diagonals apart. These facts prevent inferring the occurrence target
from the already proved abundance of settled diagonal colors. They do
not rule out useful patches in the moving region nearer the center.

## Mandatory negative controls

All eight requested controls were reproduced. The machine-readable
record is [evidence/negative-controls.json](evidence/negative-controls.json);
the fresh formal logs are in [evidence/controls](evidence/controls/).
The record distinguishes finite calculations, archived source identity,
fresh compilation, official partial checking, standalone kernel replay,
and transitive axiom audits.

| Control | Preserved source and scope |
|---|---|
| Period-36 permanent cancellation | RULE30-033 `RayEther` and RULE30-034 `EtherFork`; the periodic tile, finite defect controls, and universal archived proof were replayed. |
| Squares and even parity in neighboring windows | RULE30-040 `PeriodTenControl`; all 1,550 updates of the spatially 155-periodic, temporally 10-periodic orbit were checked. |
| Singleton ages 16, 37, 58, 79 | `JointTimingControls.singleton_squares`; the eastern pairs are `01,00,11,10` and the western bits `1,1,0,0`. |
| Compensation at ages 292 through 295 | The same control theorem; eastern pairs `00,01,11,10` occur with western parity one while the compared center readings agree. |
| Competing 68-tick loops | RULE30-039 `StripLiftWitness`; both loops and their common narrow projections were replayed. These are driven strips, not claimed full singleton orbits. |
| Four-site arbitrary information | RULE30-036 `EastLanguage` and `Infinite`; the arbitrary payload theorem and local transitions were replayed. The construction has a controlled exterior at site five. |
| Finite-shadow ancestry | RULE30-034 `DeepShadow`, `Geometry`, and `ProbeKernel`; the original universal assembly and an independent concrete instance were replayed. |
| Rule 150 singleton | RULE30-034 `Front150` and RULE30-040 `JointTimingControls`; the recursive and puncture theorems were replayed, with separate finite checks. |

For focused legacy modules that lack the official prize import, the
qualification copy prepends exactly one line importing
`Ruliology.CellularAutomata.Rule30Prize` and retains every original byte
after that line. Both original and qualification-copy hashes are recorded.
Original modules receive their own standalone replay; the original
RULE30-034 replay script is also executed unchanged. This packaging
operation changes no theorem statement or proof.

## Qualification and reproducibility

The completed combined proof used Lean 4.35.0 on these official kit
revisions:

* `6289b3b984d26df4885564eced98164cad388bd2`
* `c8d7315957ec96a071e047e0a793c3cdb93acd54`

Both checkouts are on the same host. This is independent checkout and
kernel replay, not an independent-machine replication. The earlier
support/control logs are retained separately under `evidence/prior`.

The identical assembled source has SHA-256
`62a0ae0fcb66100fd39c90ab925896f124b3b71f9eef7141e75b467e4b3919b2`.
Both runs checked all 12 selected headlines, replayed 9,260 local
declarations, and audited their complete axiom dependency closures. Most
of those declarations are finite data, finite checks, and generated
helpers; they are not 9,260 independent mathematical contributions.
The only axioms used were `propext`, `Classical.choice`, and `Quot.sound`.

The final replay assembles the exact local source modules, compiles them,
uses the unmodified official partial checker, runs `leanchecker`, and
audits every local declaration transitively. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted. It also requires the
complete-claim checker to reject `problem1` with no verified target,
so a partial result cannot silently be presented as the prize theorem.

```sh
bash replay.sh /absolute/path/to/Rule30PrizeKit
python3 generate_mixed_clock.py --check
python3 audit_mixed_clock.py
python3 western_deadline_control.py
python3 control_replay.py --help
```

The headline list, cryptographic manifest, final replay logs, certificate
generator, independent validator, and assembled `Rule30Submission.lean`
are included. See `evidence/qualification.json` for the summarized
results and `SHA256SUMS` for file fingerprints.

The entire workflow took 877.844 seconds on `c8d7315` and 886.501 seconds
on `6289b3b`, running concurrently. Peak resident memory was 1,273,968
and 1,273,424 KiB, respectively. The certificate core alone compiled in
235.09 seconds in the preceding isolated check. This exceeds the current
official catalog's one-minute certificate-build budget. This research
release does not claim acceptance as a kit catalog contribution.

## Remaining universal gap

The alternating clock, arbitrary positive center periods, and arbitrary
transients have not all been excluded. The genuine singleton still
requires an incompatibility that persists at unbounded ancestry depth.
The period-36, periodic-orbit, and finite-shadow controls explain why
local parity identities or separate recurrence statements cannot supply
that incompatibility by themselves.

David Boyd (Bropdrop) directed the investigation. OpenAI Codex developed
the calculations and formal proofs. The official kit supplies the
singleton dynamics, masked-column obstruction, ranked-word composition,
and alternating reconstruction results. Historical priority of any new
consequence is not established by this study.
