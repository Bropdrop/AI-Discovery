# Discovery IV qualification of the 61 public Lean modules

The verifier ran on commit `1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d` from a fresh HTTPS clone of the public repository. The anonymous remote reported this commit both for the review branch and for pull request 1. Every study source matched its Git blob and the SHA-256 recorded by the previous public replay. [Public commit](https://github.com/Bropdrop/AI-Discovery/commit/1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d) · [Public refs](public-refs.txt) · [61 source checksums](public-61-sources.sha256)

The new run used Lean 4.33.1. GitHub’s release metadata and the local Linux distribution archive agreed on the archive length and SHA-256. The compiler, Lake and `leanchecker` executables matched their contents in that archive byte for byte. The public verifier checked the 10 Git revisions in the input lock, generated fresh objects for the study in an empty temporary directory, and invoked `leanchecker` on each study module. It audited every theorem owned by those modules, allowing only `propext`, `Classical.choice` and `Quot.sound`. The external Lean and Mathlib dependencies came from the pinned local runtime. [Toolchain and dependency provenance](provenance.json) · [Complete verification transcript](public-61-replay.txt)

## Reproduction

Restore the pinned formal-conjectures project and install the matching Lean release as described in the original [public reproduction guide](https://github.com/Bropdrop/AI-Discovery/blob/1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d/studies/governed-discovery/REPRODUCE.md). From the fresh public checkout, run the following command with that compiler on `PATH`.

```sh
python3 -I studies/governed-discovery/verify.py --project /path/to/pinned/formal-conjectures
```

The recorded successful run used an isolated snapshot of the pinned dependency checkout. An initial attempt encountered a dependency object being rebuilt by another process. The affected objects were restored and the full verifier was restarted from its first module.
