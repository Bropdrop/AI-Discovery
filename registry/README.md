# Discovery registry

The registry contains 34 claims in release candidate 0.1.0-rc.1. Thirty have formal proofs, three have formal refutations, and one remains open. Each entry has a stable ID, a mathematical statement and scope, separate validity and originality labels, credited sources, and a description of its limits. Each formal result names the Lean theorem and the source file checked in the release. [Machine-readable registry](claims.json) · [Declaration replay and axiom audit](../studies/governed-discovery/verification/iii/full-replay.txt)

| Selected entry | Result |
| --- | --- |
| `core.A186997.bala-resolution` | The unique series defined by A186997 satisfies both of Peter Bala’s 2016 exact 2-adic valuation conjectures. Volkan Yildiz had already proved its full parity law in 2011. [Proof and antecedents](../studies/governed-discovery/research/a186997.md) |
| `core.composite-support` | For modulus and arity greater than one, the fixed point has precisely repunit support exactly when the modulus is prime and the arity is a power of that prime. [Classification](../studies/governed-discovery/research/composite.md) |
| `core.theta-cross-congruence` | For every positive index n, the sum A268300(n) + A268301(n−1) is divisible by 4ⁿ. At n=2 the quotient is seven. [Proof](../studies/governed-discovery/research/theta.md) |
| `prior.A267515` | R. J. Mathar reported the failure at index 62 in 2019. A kernel computation checks the two center bits that refute the recurrence. [Prior results](../studies/governed-discovery/research/previous-results.md) |
| `prior.A402459.open` | The unrestricted ternary square-shift question remains open. Separate records give sparse exclusions and the precise reach of the local congruence evidence. [Partial results](../studies/governed-discovery/research/previous-results.md) |

## Interpreting a record

**FORMALLY_PROVED** applies to the stated claim and hypotheses. **DISPROVED** applies to the stated proposition and identifies its formal refutation. **OPEN** identifies an unresolved question and carries no proof declaration for the full statement. A conditional theorem can have a formal proof even when its hypothesis remains open.

**KNOWN** identifies a result already recorded or established by public work. **INDEPENDENTLY_REDISCOVERED** records a derivation with a relevant prior result or implication. **NEW_FORMALIZATION** describes the implementation recorded here. **POTENTIALLY_ORIGINAL** describes a result for which the documented targeted search found no earlier matching proof. It makes no assertion of priority. **OPEN** as a historical label accompanies the unresolved ternary question. Each record’s attribution field gives the specific evidence. [Public historical evidence](../studies/governed-discovery/history/public-evidence.md) · [Governance](../governance/README.md)

## Validate the registry

Run the following command from the repository root with Python 3.9 or later.

```sh
python3 registry/validate.py
```

The validator checks claim IDs, statuses, local references, module hashes, theorem names, the axiom set of each theorem, and the recorded module replay. The pinned Lean build and independent checker can be rerun with the study’s reproduction instructions. [Reproduce the proofs](../studies/governed-discovery/REPRODUCE.md)
