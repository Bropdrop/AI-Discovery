# Governed Discovery v0.3.0-rc.1

This is a draft review candidate on Bropdrop’s research branch. The source snapshot includes both manuscripts, every Lean proof, generated certificates, checked search results, historical references and verification transcripts. The focused ZIP includes the local Lean import closure and dependency pins. The complete ZIP adds the inherited research history and baseline evidence. The bundle contains the Git history reachable from the evidence source commit. [Research findings](../../DISCOVERY-V.md) · [Draft PR #3](https://github.com/Bropdrop/AI-Discovery/pull/3)

| Download | Contents |
| --- | --- |
| [Focused evidence ZIP](Discovery-V-Evidence-v0.3.0-rc.1.zip) | Current research, both manuscripts, public upstream evidence, catalog ledger, kernel logs and Lean sources needed for replay |
| [Complete snapshot ZIP](AI-Discovery-v0.3.0-rc.1.zip) | Entire research tree at the evidence source commit |
| [Git bundle](AI-Discovery-v0.3.0-rc.1.bundle) | Source snapshot and full reachable Git history |
| [Archive SHA-256](ASSETS.sha256) · [Evidence source commit](SOURCE_COMMIT) | Identity and integrity for the downloaded snapshots |
| [Complete file manifest](SHA256SUMS) · [Focused file manifest](LIGHTWEIGHT.sha256) | Per-file SHA-256 values, relative to the repository root |

## Qualification result

The anonymous proof checkout at `5ee724499f09306c29fbd61203ee6246d9423a4c` passed 143 independent module replays. Its transitive audit checked 5,459 theorem declarations and observed only `propext`, `Classical.choice` and `Quot.sound`. The UTC completion time was 2026-11-28T02:54:46+00:00. A separate full-grid run audited 3,337 declarations and regenerated all 3,168 model comparisons. [Qualified proof revision](https://github.com/Bropdrop/AI-Discovery/commit/5ee724499f09306c29fbd61203ee6246d9423a4c) · [Machine-readable qualification](../../studies/discovery-v/verification/qualification.json) · [Complete kernel transcript](../../studies/discovery-v/verification/anonymous-full-replay.txt) · [Catalog audit](../../studies/discovery-v/catalog/results/full-audit.txt)

## Verify the evidence

For the focused ZIP, enter its extracted top-level directory and run `sha256sum -c releases/v0.3.0-rc.1/LIGHTWEIGHT.sha256`. For the complete ZIP, run `sha256sum -c releases/v0.3.0-rc.1/SHA256SUMS`. Git’s ZIP archive comment contains the evidence source commit. The archive checksums and public retrieval receipt are recorded after source freeze, avoiding a self-referential checksum. [Public retrieval](../../reviews/v0.3.0-rc.1/README.md)

With the full Git checkout, run these commands from the repository root.

```sh
python3 -I registry/validate_v.py
python3 -I studies/discovery-v/verification/check_manifests.py
git bundle verify releases/v0.3.0-rc.1/AI-Discovery-v0.3.0-rc.1.bundle
```

To regenerate the archives, use `python3 releases/v0.3.0-rc.1/make_assets.py --source "$(cat releases/v0.3.0-rc.1/SOURCE_COMMIT)" --output /tmp/discovery-v-rebuilt` from the repository root. The output directory must have no files bearing the three target names.

## Reproduce the mathematics

Use Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The formal-conjectures checkout, Mathlib and every Lake package are pinned in the dependency manifest. Put the pinned Lean installation’s `bin` directory on `PATH`. From the repository root run

```sh
python3 -I studies/discovery-v/verification/prepare_dependencies.py /tmp/discovery-v-pinned
python3 -I studies/discovery-v/verification/replay_all.py --build-dependencies --project /tmp/discovery-v-pinned
```

Use Lake’s pinned package manifest when fetching dependencies. If the dependencies are already built at their pinned revisions, omit `--build-dependencies`. The verifier checks every package HEAD, recompiles the research modules in a new temporary object directory, scans their sources, rejects custom axiom declarations and unexpected transitive axioms, prints the axiom dependencies of each project theorem and reruns the independent checker on every compiled module. The archived upstream A368635 statement template contains the platform’s original `sorry` in `main`. The submitted `OMA.solution` uses the type of that declaration. The upstream transitive audit reports exactly `propext`, `Classical.choice` and `Quot.sound` for the solution. The template is preserved verbatim as historical evidence, separately from the research-module source scan. [Lean pins](../../studies/governed-discovery/dependencies/pins.json) · [Anonymous full replay](../../studies/discovery-v/verification/anonymous-full-replay.txt) · [Original upstream CI verdict](../../studies/discovery-v/evidence/a368635/official/verdict.json)

The catalog pipeline is reproducible from the pinned catalog and OEIS archive, or from the included small offline sample. It records unsupported input lines explicitly, regenerates entire proof sources and checks the corresponding polynomial equalities and first disagreements. The README documents the exact commands. [Catalog reproduction](../../studies/discovery-v/catalog/README.md) · [Independent regeneration transcript](../../studies/discovery-v/verification/anonymous-catalog.txt)
