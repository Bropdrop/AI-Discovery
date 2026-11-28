# Governed Discovery v0.1.0-rc.1

Bropdrop authorized this public review branch on November 28, 2026. The two exact 2-adic valuations for OEIS A186997 are the principal finding. The earlier parity result is due to Yildiz. An independent reviewer can compare the formal statement with Bala’s conjectures, read the proof, verify the transcript and rerun the checker. [Human proof and historical sources](../../studies/governed-discovery/research/a186997.md) · [Lean theorem](../../studies/governed-discovery/lean/A186997Resolution.lean)

| Qualification | Recorded result |
|---|---|
| Compiler | Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Reproduction environment | Ten pinned Git revisions including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Baseline | All 24 original Lean sources match commit `7d38016393726944be1b64dd9f435305437c3540` |
| Compilation and replay | All 61 modules compiled with warnings as errors and passed independent `leanchecker` replay |
| Axiom audit | 1,564 theorem declarations, including generated and private declarations. The allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. Every project module was checked for custom axioms. The source scan also excludes `sorry`, `admit` and `native_decide`. |
| Verification interval | 2026-11-28 01:18:51 to 01:22:53 UTC |
| Human peer review | Pending |

[Complete transcript](../../studies/governed-discovery/verification/iii/full-replay.txt) · [A186997 axiom output](../../studies/governed-discovery/verification/iii/a186997-axioms.txt) · [Replay instructions](../../studies/governed-discovery/REPRODUCE.md) · [Versioned registry snapshot](registry.json) · [Agent and source provenance](../../PROVENANCE.md)

## Verifying a downloaded copy

The evidence ZIP and Git bundle contain the same source commit. The packaging commit adds those assets and their digests to the review branch. The ZIP unpacks to one research directory. From that directory run the first command below. From a checkout of the packaging commit run all three commands.

```sh
sha256sum -c releases/v0.1.0-rc.1/SHA256SUMS
sha256sum -c releases/v0.1.0-rc.1/ASSETS.sha256
git bundle verify releases/v0.1.0-rc.1/AI-Discovery-v0.1.0-rc.1.bundle
```

The Git bundle includes the source history through the recorded source commit. To restore it into a separate directory, run the command below from the packaging checkout.

```sh
git clone -b review/governed-discovery-v0.1.0-rc.1 releases/v0.1.0-rc.1/AI-Discovery-v0.1.0-rc.1.bundle restored-research
```

The source manifest covers every file in the source commit except the manifest itself. The packaging manifest separately covers the ZIP, the bundle and the file recording the source commit. Git binds the two manifests into the review branch’s history. The branch carries the release candidate pending human review.
