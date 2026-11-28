# Governed Discovery v0.2.0-rc.1

Bropdrop authorized a dedicated research review branch and draft PR on November 28, 2026 UTC. The v0.1.0-rc.1 tree remains intact. The registry preserves its 30 proved claims, three refuted claims and one open question. A six-axis overlay qualifies all 34, and 13 additional records cover the IV results, falsification and open candidates. External publication, merger and a final GitHub release require separate owner action. [Research overview](../../DISCOVERY-IV.md) · [Registry](../../registry/discovery-iv.json) · [Attribution](../../PROVENANCE.md)

## Verification

A fresh anonymous checkout at `1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d` yielded the original 61 Lean sources. Each was compiled with warnings as errors and independently replayed with Lean 4.33.1. The transitive audit covered 1,564 declarations in those files. The combined suite adds seven modules and audits 1,705 declarations across 68 modules. Each module passed a separate `leanchecker` invocation. The verifier scans for `sorry`, `admit`, `axiom` and `native_decide`, rejects project axioms and permits only `propext`, `Classical.choice` and `Quot.sound` transitively. The exact pinned dependencies were reused. Fresh independent study builds produced new objects. The compiler binary matches the executable in the official release. [Baseline run and toolchain provenance](../../studies/discovery-iv/qualification/lean-baseline/README.md) · [Combined transcript](../../studies/discovery-iv/qualification/combined-replay.txt)

The source review records the propositions, roles and dependencies of all 1,564 baseline declarations. Of them 84 are explicitly registry-linked, 220 are other public theorems, 221 are named private lemmas and 1,039 are generated. The review identifies the offset extension for A397588, the separate written bridge for the Fuss–Catalan closed form, and the conditional scope of the A402459 results. The 17 OEIS records used for this review retain their source hashes and attributions. Historical priority, external submissions and official verdicts have their own fields. [Claim correspondence](../../studies/discovery-iv/qualification/correspondence/README.md)

## Reproduction

From the root of the source snapshot run the following. The first integrity command covers the source and supporting evidence. The original baseline checker uses an anonymous public checkout. Its optional full catalog run downloads the two pinned public inputs and checks every match and summary byte.

```sh
sha256sum -c releases/v0.2.0-rc.1/SHA256SUMS
python3 registry/validate.py
python3 registry/validate_iv.py
python3 -u studies/discovery-iv/qualification/check_baseline.py --full-catalog
python3 studies/discovery-iv/qualification/adversarial.py
python3 studies/discovery-iv/qualification/check_other_results.py
python3 -B studies/discovery-iv/arithmetic/cartier_a186997.py
python3 -B studies/discovery-iv/arithmetic/check_density_certificate.py
python3 -B studies/discovery-iv/arithmetic/check_next_order.py
python3 -B studies/discovery-iv/arithmetic/check_transfer.py
(cd studies/discovery-iv/candidates && python3 -B -m unittest -v test_discovery)
```

For an independent kernel replay, install Lean 4.33.1, restore the ten public source revisions into an empty directory and build the library imports. The source-only route requires disk space and build time. Existing compiled dependencies at the pinned revisions also work by omitting the last option.

```sh
elan toolchain install leanprover/lean4:v4.33.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
python3 studies/governed-discovery/governance/restore_sources.py /tmp/discovery-iv-dependencies
python3 studies/discovery-iv/qualification/replay_all.py --project /tmp/discovery-iv-dependencies/formal-conjectures --build-dependencies
```

The evidence ZIP and standalone Git bundle carry the same research source commit. The separate A186997 ZIP contains the seven-module Lake project, pinned dependency lock, written proof and independent replay transcript. The preprint’s source and PDF accompany the full evidence ZIP. From the packaging checkout verify the packaging manifest and bundle.

```sh
sha256sum -c releases/v0.2.0-rc.1/ASSETS.sha256
git bundle verify releases/v0.2.0-rc.1/AI-Discovery-v0.2.0-rc.1.bundle
```

The manifests describe the packaging boundary. The inherited release keeps its own manifests. This version’s source manifest hashes all files in the source commit except itself. Its packaging manifest hashes all three archives and the recorded source identifier. The package commit pins the two manifests in Git. The timestamped scientific evidence identifies the Codex agent and verified GPT-6 family. Bropdrop reported selecting `gpt-6.2-astra` with `ultra` effort. Exact backend routing and reasoning effort remain user-reported.

## Source and experimental evidence

The source data include public OEIS records and Vincenzo Librandi’s A186997 table under CC BY-SA 4.0. The independent calculation agrees with all 101 published entries in the table. The broader falsification tests compare 300 theta indices, both sign and index shifts, and all 105 distinct pairs among 15 signed Hanna parameters. [OEIS data terms](https://oeis.org/wiki/Legal_Documents) · [A186997 source table](https://oeis.org/A186997/b186997.txt) · [A186997 checks](../../studies/discovery-iv/qualification/adversarial.txt) · [Other principal results](../../studies/discovery-iv/qualification/other-results.txt)

The exact residue-density and signed-congruence arguments have independent computational and mathematical reviews. The full compositions theorem and the lower-limit result for A363410 have written proofs. Their verification scopes are recorded claim by claim. [Independent arithmetic review](../../studies/discovery-iv/qualification/arithmetic-review/README.md) · [Candidate evidence](../../studies/discovery-iv/candidates/README.md)
