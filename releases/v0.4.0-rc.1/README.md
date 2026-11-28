# Governed Discovery v0.4.0-rc.1

This branch is a draft for independent review. It builds on the published PR #3 head `bc130307d944c80306610a472ac077fd9729fcea`. The earlier release candidates retain their original files and identifiers. [Research report](../../DISCOVERY-VI.md) · [Review PR](https://github.com/Bropdrop/AI-Discovery/pull/4) · [Benchmark](../../studies/discovery-vi/blind/README.md)

## Download and verify

[Evidence ZIP](Discovery-VI-Evidence-v0.4.0-rc.1.zip) · [Incremental Git bundle](AI-Discovery-v0.4.0-rc.1.bundle) · [Asset SHA-256](ASSETS.sha256) · [Per-file SHA-256](PAYLOAD.sha256) · [Source commit](SOURCE_COMMIT)

The ZIP includes the research tree, all local proof sources, both new manuscripts, prior manuscripts, engine and curator records, a complete integrated verification transcript, toolchain/dependency pins and a member-by-member SHA-256 ledger. The compiler executable and the third-party Mathlib cache are obtained from the pinned upstream distributions. The incremental Git bundle carries the research commits after PR #3. It requires the baseline Git object graph. The ZIP can be used independently of that bundle.

```sh
sha256sum -c releases/v0.4.0-rc.1/ASSETS.sha256
unzip -q releases/v0.4.0-rc.1/Discovery-VI-Evidence-v0.4.0-rc.1.zip -d /tmp/discovery-vi-evidence
(cd /tmp/discovery-vi-evidence/Discovery-VI-Evidence-v0.4.0-rc.1 && sha256sum --quiet -c PAYLOAD.sha256)
git bundle verify releases/v0.4.0-rc.1/AI-Discovery-v0.4.0-rc.1.bundle
```

For a public-source build, clone the repository without credentials, check out the SHA in `SOURCE_COMMIT`, then run the integrated verifier. The compiler is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. A standard distribution for the requested architecture and the public repositories in the lock file suffice. Existing Mathlib cache objects are permitted for the ten pinned external repositories. The verifier rebuilds every project module in a fresh temporary directory, compiles missing imports, collects the transitive axioms for every project theorem and executes the separate leanchecker binary on every project module. [Integrated verifier](../../studies/discovery-vi/verification/README.md) · [Dependency commits](../../studies/governed-discovery/dependencies/pins.json) · [Lake manifest](../../studies/governed-discovery/dependencies/lake-manifest.json)

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git /tmp/discovery-pinned
git -C /tmp/discovery-pinned checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd /tmp/discovery-pinned && lake exe cache get)
python3 -B studies/discovery-vi/verification/replay_all.py --repo "$PWD" \
  --project /tmp/discovery-pinned --lean-bin "$(lean --print-prefix)/bin" \
  --jobs 2 --require-blind > /tmp/discovery-vi-full-replay.txt
```

To regenerate the downloadable evidence bytes from Git, use `python3 releases/v0.4.0-rc.1/make_assets.py --source "$(cat releases/v0.4.0-rc.1/SOURCE_COMMIT)" --output /tmp/discovery-vi-regenerated` from this repository. The bundle is identified by its source commit, advertised ref and required parent. Different Git compression implementations can produce byte-distinct packs for the same objects. The asset manifest authenticates the files actually released. The subsequent public-retrieval receipt records the downloaded assets and the restored Git tree. [Retrieval receipt](../../reviews/v0.4.0-rc.1/public-retrieval.json)
