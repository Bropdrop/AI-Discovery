# Discovery VI kernel replay

Place `replay_all.py` in `studies/discovery-vi/verification/`, alongside the release’s `prepare_overlay.py`. Provide a local formal-conjectures checkout with the pinned packages and the pinned Lean 4.33.1 compiler. The driver uses only Python’s standard library, Git, Lean, Lake and leanchecker. [Driver](replay_all.py)

```sh
python3 studies/discovery-vi/verification/replay_all.py \
  --project /path/to/formal-conjectures \
  --lean-bin /path/to/lean-4.33.1/bin \
  --jobs 2 --require-blind > discovery-vi-full-replay.txt
```

From a separate directory, pass `--repo /path/to/AI-Discovery`. The loader uses the same five baseline source directories as the published V driver. Within the V catalog, the full generated version takes precedence over its identically named short sample. Other duplicate module names fail validation. It expects 143 baseline modules and adds every direct Lean file in `studies/discovery-vi/lean/` and `studies/discovery-vi/blind/generated/`. Counts for each group appear at the start of the transcript. `--require-blind` rejects a missing or empty blind-generated directory for the release run.

A fresh temporary directory holds all selected sources, objects and the Mathlib overlay. The driver checks the exact compiler revision and ten source pins, scans all staged proof sources for the baseline’s disallowed terms and tests all selected external imports for object availability. The release overlay preparer symlinks the existing Mathlib cache and compiles missing imported Mathlib modules into the separate temporary overlay. Existing prebuilt package objects are used under their pinned source checkouts; this is a fresh build of the research proofs, not a from-source build of the entire Lean toolchain and Mathlib.

A dependency-aware scheduler runs at most two compiler subprocesses by default, capped at three with `--jobs 3`, and limits each project compiler to one Lean task thread. The transitive axiom audit uses the public baseline verifier’s audited theorem collector and rejects custom project axioms. Every compiled module then receives its own leanchecker process. Independent outputs are printed in a stable topological order. Pinned heads and source hashes are part of the transcript. A change to the staged proof sources or their set invalidates the run.

Use `--only MODULE [MODULE ...]` for a smaller run that builds the complete local import closure. The PASS count at the end is the number actually checked. The first smoke run compiled two independent roots plus one dependency and checked 49 project theorem constants. A separate smoke run selected ForeignBaseBound and exercised a genuinely absent Mathlib.Computability.DFA cache object. [Concurrent smoke test](smoke-replay.txt) · [Missing-import smoke test](smoke-overlay-replay.txt)

The independent public checkout is identified in [full-replay-identity.txt](full-replay-identity.txt). The complete compiler, axiom and kernel output is in [full-replay.txt](full-replay.txt).

To check the blind input commitments, replay the frozen scanner, reproduce both scores, and rerun the numeric witnesses and support-class tests, use the command below. It works from temporary copies and checks the original input hashes again on exit. [Companion transcript](companion-replay.txt)

```sh
python3 -I -B studies/discovery-vi/verification/verify_companions.py
```

A separate verifier repeated the closure of six named declarations’ modules from another clean anonymous checkout of the same frozen commit. The closure contained 62 modules and 867 theorem declarations. For the same selection, append the following arguments to the full verifier command. [Dated second replay](named-claims-second-replay.txt) · [Named-source hashes](named-claims-second-sources.json)

```text
--only A186997PrimeCounterexamples PrescribedSupportPrefix PurePrefix ReflectedOptimalModulus ReflectedPrimaryLifts RepunitNumeralDFA
```
