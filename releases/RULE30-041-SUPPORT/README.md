# RULE30-041 qualified partial research release

The source commit is `20fb4ba8664f1b90dc0b57ed510ee45605a683ba`; its prerequisite baseline is
`e371d3e4e456fe1e2294e522409e0786443f0cd0`. Problem 1 remains open.

The ZIP contains all source and evidence for the new study. The incremental
Git bundle preserves that source commit on top of the recorded baseline.
Both official-kit checkouts passed partial checking, standalone kernel
replay, and the all-local transitive axiom audit on the same host.

For the complete scope and reproduction commands, read
`studies/rule30-041-support/README.md`. The previously preserved negative
control modules are available in the repository at the baseline commit.

Rebuild the archive and bundle from a clone containing the source branch:

```sh
git archive --format=zip --output RULE30-041-SUPPORT-evidence.zip 20fb4ba8664f1b90dc0b57ed510ee45605a683ba studies/rule30-041-support
git bundle create RULE30-041-SUPPORT-increment.bundle research/rule30-041-support ^e371d3e4e456fe1e2294e522409e0786443f0cd0
```

The bundle command should be run while the branch points at SOURCE_COMMIT;
using a later branch tip adds later commits. To restore the exact source,
fetch the bundle into a repository containing the prerequisite baseline,
then check out SOURCE_COMMIT. The manifest records the actual release
bytes; `git bundle verify` validates the bundle and its prerequisite.
