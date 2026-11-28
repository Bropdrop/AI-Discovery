# Rule 30 research dossier

David Boyd (GitHub Bropdrop) directed this research. OpenAI Codex developed the arguments, formalizations, computational controls and preservation records. Wolfram and the cited contributors supplied the official definitions, the checker and imported results. The prize asks whether the center of the unique singleton orbit is eventually periodic. The conclusion would exclude every positive temporal period after every finite transient. The current conditional proof ends at a specific unproved parity assertion.

## Progression of the investigation

| Study | Established result | What still separates it from the prize |
|---|---|---|
| [001](../rule30-001/README.md) | Rationality criteria over the binary field, finite-prefix separation and a left-half parity identity. | A finite degree bound leaves higher-degree recurrences open. The inverse hypothesis needs its own proof. |
| [002](../rule30-002/README.md) | Spatially weighted balances and unavoidable discrepancies for a pair of observables. | Discrepancies can persist outside the center. |
| [003](../rule30-003/README.md) | Left-permutive reconstruction, the full nonlinear discrepancy update and exact propagating and synchronizing examples. | Perpetual local cancellation occurs in bona fide Rule 30 counterexamples with other initial data. |
| [004](../rule30-004/README.md) | Finite-prefix realizability at a uniform black-cell budget gives one finite ancestor. | A forbidden ancestor at the required horizon has to be forced by the actual singleton history. |
| [005](../rule30-005/manuscript.md) | Descent of minimum ancestral cost, finite directed-graph ranking certificates and a six-cell threshold. | Compactness and descent can change the witness. |
| [006](../rule30-006/README.md) and [its addendum](../rule30-006-transfer/README.md) | All-budget constraints on an enriched trace, plus cross-period white-run restrictions at a fixed west half. | A center prefix fails to determine the masked right trace. The manuscripts preserve counterexamples, including periodic candidates satisfying the local conditions. |
| [007](../rule30-007/README.md) | Finite Hankel rank, rationality and eventual periodicity coincide. Infinitely many distinct dyadic discrepancy streams suffice. The singleton supplies a lower triangular spatial matrix on selected scales. A future-cone rank deficit forces actual distinct center streams. | A genuine subsequent nonlinear layer can cancel infinitely many candidate comparisons simultaneously. |
| [008](../rule30-008/README.md) | Principal restriction, shortest-cycle singularity, extraction of a singular singleton by changing the reference, and the even-gap late-cone identity. | The causal source intervals could still have the odd-first, even-later parity pattern. An odd-gap counterexample and the matched boundary probes of Rule 102 delimit the argument. |
| [009](README.md) | Rule-specific two-tick gate, explicit onset for the short left-diagonal clock and a pointwise common prefix for two source-reading strips. | An actual unmatched gate can still cancel in the total parity of the remaining strips. |

Each linked study retains its sources, chronology, controls, qualified statements and failed routes. The individual study manuscripts give the provenance of imported facts and the limits of historical originality. The cumulative Git bundle preserves the reachable Git history of this research branch, including older archive objects.

## Dependencies and the open input

For exponents on a progression of even step, a *shell* counts the Rule 30 adjacent-black products in a specified interval of update ages with their multiplicities under Rule 150 propagation, modulo two. Distinct shells in one row occupy disjoint update ages. For every onset $M$ and positive period parameter $d$, it suffices to find one violation in an aligned progression of step $2d$ beyond $M$. The start residue may depend on $M,d$. The sufficient condition does not require success in each residue separately.

```mermaid
flowchart TD
  A["Singleton edge bits at ages 2^i+18"] --> B["Two extreme taps of the first source block vanish"]
  B --> L["Even-gap late-cone identity"]
  T["Five taps of three dyadic Rule 150 strides"] --> L
  X["OPEN: even first shell or odd later shell for each onset and period test"] --> S["Same-class zero diagonal after choosing reference"]
  L --> S
  G["Change of reference and shortest cycle on a principal submatrix"] --> S
  S --> Q["Singular selected source matrix"]
  Q --> D["Full cancellation contradicts selected-scale rank bound"]
  D --> F["Dyadic discrepancies cannot form the finite family required by periodicity"]
  F --> P["Official singleton center nonperiodicity"]
```

The 009 reduction puts the unproved input into two strips. The two-tick Rule 30 factorization transports each ray sample. The short-period onset synchronizes a growing prefix. The surviving tail parities give the shell bit after adding the known diagonal indicator. [Full 009 proof and dependency map](README.md)

The graph certificate is an alternative route to a zero diagonal. The formal shell implication uses the change-of-reference identity directly. A collision of two complete dyadic discrepancy streams gives a temporal period on a tail. Conversely, eventual periodicity yields a late periodic exponent class. The algebraic and ancestral branches supply independent restrictions and adversarial controls. Their theorems need no invented implication to the open shell assertion.

The [machine-readable dependency index](evidence/dependencies.json) records **every local declaration** of four maximal preserved Lean assemblies. Keys 004, 006, 006-transfer and 008 cover studies 001–004, 005–006, the 006 addendum, and 007–008 respectively. Each node identifies whether it is a theorem and lists its local dependencies in both its type and proof or defining expression. Private lemmas and generated declarations are included. Dependencies belonging to the imported Wolfram kit and Mathlib are covered by the historical transitive axiom audits. The [theorem index](evidence/theorem-index.tsv) identifies the theorems used transitively by the verified shell-to-prize implication and the side results retained for alternative routes and controls. Its 009 entries are classified against the strip-mismatch implication. The [009 assembly](evidence/dependencies-009.json) adds the full type-and-proof graph for that stage. [Index builder](index_baselines.py) · [Lean extractor](DependencyIndex.lean)

## Preservation and reproduction

The [baseline receipt](evidence/baseline-public.json) records the immutable head of draft PR #12, all earlier study tree IDs, and the hashes of individual files fetched without authentication, including release archives and verification transcripts. The 456 declarations of the assembled 008 module are included in the dependency index. The exact 008 sources, its two local replays and the anonymous archive replay remain available. [008 verification](../rule30-008/evidence/provenance.json) · [008 public archive replay](../../releases/RULE30-008/verification/public-retrieval.json)

From the study directory, run `python3 verify_baseline.py` to repeat the anonymous checks. Run `python3 index_baselines.py /path/to/pinned/Rule30PrizeKit` to rebuild the dependency index with the Lean 4.35.0 kit and its built dependencies. Each historical study has its own replay instructions and SHA-256 manifest.
