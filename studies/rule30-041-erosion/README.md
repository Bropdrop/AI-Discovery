# Checkerboard growth can subsequently erode: a finite-seed control

**Problem 1 remains open.** This addendum proves a limitation on retaining
checkerboard growth. Its constructed finite seed depends on the requested
growth length. It makes no new assertion that the centered singleton has
arbitrarily large checkerboards, and claims no equality for `fourCount`.

## Exact results

`Exact f w r` means that the row `f`, read westward from site `r`, matches
exactly `w` alternating cells beginning with black: it matches `w` cells
and fails the test at `w+1`.

**Exact erosion.** For any Rule 30 initial row `x`, if the patch at age
`t` and endpoint `r` has exact width `w`, then for every `k <= w` the
patch at the same endpoint at age `t+k` has exact width `w-k`.
The eastern exterior is arbitrary. The proof iterates the preserved
one-step `hold` equivalence; while the width is positive, its endpoint
is black, so that equivalence applies again.

**Unbounded growth followed by width four.** For every integer `H > 0`
there is a finite seed `x`, supported on
`[-2-4H, -H]` and black at `-H`, such that:

* At each tick `0 <= k <= H`, its patch at endpoint `-2-4H+4k`
  has exact width `2+3k`.
* At tick `H`, it therefore has exact width `3H+2` at the fixed site `-2`.
* At tick `4H-2`, its patch at that same site has exact width four.

The second conclusion follows by applying exact erosion for `3H-2`
ticks to the peak patch. This is an all-`H` theorem, not an extrapolation
of numerical examples. The source does not state `fourCount x H (-2)=H`;
the preserved growth-chain theorem is used exactly as stated.

This control rules out an unbounded lower bound on the width retained at
an arbitrary later age merely from the earlier attained width, even for
finite Rule 30 seeds. It does not rule out unbounded peak widths across
different finite singleton episodes. Controlling those peaks, or proving
the required singleton occurrence, remains a separate obligation.

## A finite compensation control in the actual singleton

The separate `computational-control/` directory reproduces a genuine
singleton ancestry segment. Its endpoints are:

| Age | Eastern endpoint | Exact width | Two cells immediately east |
|---:|---:|---:|:---:|
| 29,829 | -18 | 4 | `10` |
| 29,843 | -4 | 4 | `10` |

The fourteen transitions contain two four-site gains, three two-site
gains, and nine holds. Every intermediate width is at least four, and
the exact net change is `3*2 + 3 - 9 = 0`. Each transition is checked
against its old-row `10001`, `100`, or black-endpoint condition. The
checker generates the singleton in the opposite packed orientation
from the original search, then independently evolves the finite cone
using the eight-entry Rule 30 truth table.

This is a finite computational control, not an additional Lean theorem.
It refutes a position- and time-independent potential depending only on
the width and the two eastern bits, nondecreasing on every valid ancestry
step and strictly increasing at every four-site gain. The two endpoints
give the same potential value despite two required strict increases.
It does not refute potentials using additional ancestry information or
establish an indefinitely repeatable spacetime loop.

The richer endpoint comparison in `verify_local_return.py` shows that
the same segment also returns to the identical width, ray index
`j = t-r+w-1 = 29850`, and radius-three row neighborhood. The common
word on relative sites `[-4,+3]` is `00101100`; the first differences
are at offsets `-5` and `+4`. Thus adding that ray index and those
nearby cells to the monotone potential is still insufficient. This
witness does not exclude a radius-four potential or one using more
history. Both starting rows permit a two-site gain, while only the
first permits a four-site gain; no deterministic forward endpoint
choice is assumed.

Reproduce this finite control with:

```sh
cd computational-control
python3 verify_compensation.py
python3 verify_local_return.py
```

The fixed-site growth target remains stronger than center aperiodicity.
Arbitrarily wide correctly phased checkerboards ending at `-2` are
equivalent, up to a fixed additive width loss, to arbitrarily long black
center runs: the preserved propagation theorem gives one direction,
and the reverse black triangle gives the other. The target's exact
occurrence hypothesis is still unproved for the singleton. See the
[preserved patch theorem](https://github.com/Bropdrop/AI-Discovery/blob/c8ada6749107e409606e3186b209a27cbf45bc2a/studies/rule30-040/western-checkerboard/Patch.lean)
and the [separate mixed-clock study](../rule30-041-support/), which
excludes an infinite family of center words by a different argument.

## Source provenance

`sources/Growth.lean` and `sources/Reservoir.lean` are unchanged copies
from the existing research commit
`43839a9483616afb1669d38e4ee560f4f18e35bd`:

* [Growth.lean](https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Growth.lean)
* [Reservoir.lean](https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Reservoir.lean)

The new source is `sources/ErosionControl.lean`. `provenance.json` records
each original file hash. `assemble.py` checks those hashes, removes only
the local import lines, and concatenates the three sources in dependency
order. The resulting `Rule30Submission.lean` imports only the official
kit's `Rule30Prize` and `Rule30Realization` modules. No theorem statement
or proof body of the preserved files is changed.

The new conclusions are corollaries of the preserved construction and
one-step width law. They are a negative control for the current research,
not a claim of a new general growth mechanism or historical priority.

## Qualification

The same assembled source passed Lean 4.35.0 compilation, the unmodified
official partial-claim checker, standalone `leanchecker` replay, and a
transitive audit of all 191 local declarations on both pinned official
kit revisions:

| Official kit revision | Partial checker | Kernel replay | Transitive axioms |
|---|---|---|---|
| `6289b3b984d26df4885564eced98164cad388bd2` | Pass | Pass | `propext`, `Quot.sound` |
| `c8d7315957ec96a071e047e0a793c3cdb93acd54` | Pass | Pass | `propext`, `Quot.sound` |

The two checkouts and replay directories were separate but on the same
host, with the existing dependency cache. No independent-machine replay
is claimed. Both official complete-claim negative controls rejected
`problem1` and verified no prize target, as required for these partial
results. The two accepted headline declarations are:

* `Rule30Submission.CheckerboardErosionControl.exact_erosion`
* `Rule30Submission.CheckerboardErosionControl.arbitrary_growth_then_four`

The full transcripts and compact summary are in `evidence/`. The assembled
source SHA-256 is
`6484d2f6d4b5fb3f33e77d0909cd790815107cdfa1c63f986ff83c94dd7fce27`.

## Replay

Use the recorded Lean 4.35.0 toolchain and either pinned kit checkout:

```sh
python3 assemble.py
bash replay.sh /absolute/path/to/Rule30PrizeKit
sha256sum -c SHA256SUMS
```

The replay builds only the two official imports needed here. It does not
repeat the separate mixed-clock certificate qualification.

Prepared by OpenAI Codex at David Boyd's request. The original growth
construction and the official Rule 30 definitions retain their recorded
attribution. No complete prize claim or official prize submission has
been made by this addendum.
