# Research governance

Each registry entry identifies a mathematical claim. Record its hypotheses and quantifiers, the defining source, a proof or counterexample, the scope of any finite checks, evidence of prior work, and a stable identifier. Track proof status and historical attribution independently.

A claim marked **FORMALLY_PROVED** must have a matching Lean declaration in the release transcript, a successful axiom audit and an independent declaration replay. A **DISPROVED** claim has a counterexample or a universal refutation. **OPEN** records specify what remains to be proved. Notes accompanying previously published conjectures can identify checked intermediate identities and separately state whether the full conjecture has been formalized. A verified implication with an unproved hypothesis is recorded as an implication.

Historical labels distinguish **KNOWN**, **INDEPENDENTLY_REDISCOVERED**, **NEW_FORMALIZATION**, **POTENTIALLY_ORIGINAL** and **OPEN**. A formalization label describes this implementation. Only documented evidence can support a claim that a result or formalization appeared first.

Record each version under `releases/` with its registry snapshot, toolchain, source hashes and verification results. Changes to an already reviewed claim receive an updated version and an explanation. Research may be pushed within the owner’s authorization. Qualification precedes merger. The owner controls final publication and any subsequent versioned GitHub release.
