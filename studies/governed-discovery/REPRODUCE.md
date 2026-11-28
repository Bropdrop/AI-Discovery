# Reproduce the verification

Use Git, Python 3 and Lean 4.33.1. From a checkout of the review branch, verify the release manifest at the repository root. Then restore the pinned library sources to an empty directory. The source-only route uses the public upstream Git repositories and the official Lean release.

```sh
sha256sum -c releases/v0.1.0-rc.1/SHA256SUMS
python3 registry/validate.py
cd studies/governed-discovery
elan toolchain install leanprover/lean4:v4.33.1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
python3 governance/check_baseline.py
python3 governance/restore_sources.py /tmp/wolfpack-replay
python3 verify.py --project /tmp/wolfpack-replay/formal-conjectures --build-dependencies
```

The source restoration command verifies the exact commit of every checkout. Building the imported Mathlib modules from source can take time and disk space. With matching compiled dependencies, omit `--build-dependencies`. The proof verification uses a new temporary directory on each run. [Independent source restoration transcript](verification/iii/restored-source-pins.txt)

The project verifier checks all ten dependency revisions and the exact compiler build, compiles every mathematical module with warnings as errors, audits the transitive axioms of every project theorem, then starts a separate `leanchecker` process for each module. The checker replays the module’s declarations against its imports. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. [Full verification transcript](verification/iii/full-replay.txt)

The baseline manifest covers the original 24 source modules. Alternate standalone modules for earlier OEIS results preserve their mathematical definitions, with the original statement identifiers and prior contributions recorded in the source correspondence report. [Source correspondence](research/previous-results.md)

OEIS entries and term tables belong to their credited contributors and the OEIS Foundation and are distributed under CC BY-SA 4.0. The entry IDs, original attributions and public data revision are preserved wherever source data are included. The pinned library trees retain their own licenses. [OEIS terms](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement)
