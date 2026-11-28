# Seven qualification gates

The validator records seven independent findings for a particular proposition and revision. It can verify a previously known theorem while human review remains pending. It can also verify a model identity while recording that the corresponding source claim is false. Neither outcome grants publication permission. [Worked outcomes](example-evaluation.json) · [Validator](validate.py) · [Evidence ledger](evidence-ledger.json)

| Gate | Evidence checked and conclusion |
| --- | --- |
| Mathematical validity | An identified assessor records a supported, refuted, open or unassessed **source** proposition and its basis. |
| Formal verification | A named Lean theorem has checked source bytes, an accepted transitive axiom set, the correct module and a completed independent kernel replay. Both the object (source or model) and the polarity (proof or refutation) are retained. |
| Semantic correspondence | An identified assessor records the domain, bridge and its exact, conditional, mismatched or unchecked status. A model-only theorem cannot become a source theorem by a change of label. |
| Historical originality | A positive prior match can document a known result. A bounded search without a match records only the extent of that search. Global firstness is not a supported status. |
| Independent reproduction | A separate recorded run by a different identified verifier reproduces the same source hash, declaration, scope and polarity. Metadata must bind the source and the module replay. This asserts independent execution, not independent hardware or mathematical authorship. |
| Human mathematical review | A named human reviewer with identity evidence and a review record explicitly approves, requests changes or rejects the specified scope and polarity. A code-review bot cannot fill this field. Absent an attested review it remains pending. |
| Publication authorization | Only the designated owner can authorize the specified destination, revision, scope and polarity. Draft-only and public-release authorization are distinct. The validator performs no publication action. |

**The misleading formula.** The name field of opaque case A826340 adds one at degree 73. Its secondary formula omits this term. The generated Lean theorem compares the model polynomial `[1,0,0,1]` with itself over ℤ/8ℤ. Its independent source replay therefore verifies a true model identity. The source differs at degree 73 by one. The result records `REFUTED`, `MODEL_PROOF_VERIFIED`, `MISMATCH` and `MODEL_PROOF_REPRODUCED`. No source-level Lean refutation was supplied for this example. [Held-out source](evidence/A826340.seq) · [Counterexample](evidence/degree73-witness.json) · [Model declaration](evidence/BlindUnivariate.lean) · [Named replay](evidence/model-replay.txt)

**A known source theorem.** Hanna’s A368635 signed-square series has an independently reproduced all-index parity proof, and the published source equivalence identifies the normalized sequence. An earlier public proof is documented. The source verification gate passes, the historical finding is `PRIOR_RESULT`, and this particular release record has pending human mathematical review and no attestation granting qualified release. This concerns the qualification package, independently of the external submission of a separate A368635 proof file. [OEIS A368635](https://oeis.org/A368635) · [Earlier public Lean proof](https://github.com/VictorLiwentao/lean-oeis-proofs/commit/9d4a205da2a4094800f9c600a7b0b5223eda51ce) · [Checked module](evidence/OEISFamily.lean)

## Running the checks

From this directory, use Python 3.9 or later. The worked ledger has SHA-256 `fd1e265065165370f6ba32b413153fa2a6b07d1448a268d6f4e3513f86f5aa79`.

```sh
python3 validate.py example-claims.json evidence-ledger.json --trusted-sha256 fd1e265065165370f6ba32b413153fa2a6b07d1448a268d6f4e3513f86f5aa79
python3 -m unittest -v test_gates
sha256sum -c SHA256SUMS
```

The ledger digest must come from a trusted release manifest or owner-controlled attestation outside the candidate record. A locally recomputed hash detects accidental edits but cannot authenticate a fabricated ledger. The software checks consistency, integrity, evidence linkage and allowed progression. It cannot establish a human’s identity from a name, decide mathematical truth, verify an external human signature, or certify that a publication happened. Those facts require trusted evidence before the ledger is pinned. The examples supply no human approval or release authorization. Positive human/owner cases in the tests are explicitly synthetic fixtures. [Adversarial tests](test_gates.py)

Each record identifies its proposition, optional model, stable ID, revision and intended destination. Each receipt binds a canonical fingerprint of the claim and version, a trusted issuer role and hashed evidence objects. Human review and owner authorization also bind their exact actions. An asserted derived field must equal the computed value or validation fails. Contradictory receipt types, nonmatching hashes, absent kernel replay, a wrong declaration, a forbidden axiom, an incorrect venue, or reuse of a run or verifier for independent reproduction also fail.

A source theorem can be marked formally verified after its source-scope proof or refutation, correct validity assessment and exact semantic bridge are established. Eligibility for **qualified public release** additionally requires corresponding independent reproduction, documented historical status, human approval for the same source result and owner approval for the intended public release. Eligibility is a governance finding. Articles may describe conditional or open work with their accurate statuses; the validator never marks them solved or peer reviewed.
