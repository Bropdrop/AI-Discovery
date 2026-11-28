# Finite support of modular pointed polynomial drivers

The nilpotent-coefficient criterion decides finite support for $S=xP(S)$ with arbitrary polynomial $P$ over any $\mathbb Z/m$, $m\ge1$, including zero-divisor slopes. The result includes an executable Lean Boolean with a reflection theorem and exact Picard reconstruction over prime powers. [Mathematical proof and scope](finite-drivers.md) · [Lean reflection](lean/FiniteDriverDecision.lean) · [Test transcript](verification/independent-tests.txt)

From this directory, run the following commands with a built formal-conjectures project at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its pinned Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python replay.py --project /path/to/formal-conjectures --bin /path/to/lean-4.33.1/bin
python tests/check_finite.py
sha256sum -c SHA256SUMS
```

The replay checks Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. It compiles every local dependency from the included source in a fresh temporary directory and audits every locally owned theorem for transitive axiom dependencies before invoking the standalone kernel checker on each module. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The fourteen earlier dependency modules are byte-identical copies from the prior research work. Four new modules carry the proofs. [Full replay](verification/full-kernel.txt)

The written arbitrary-ring nilradical criterion and the sharp linear degree bound extend beyond the compiled residue-ring classification. Research conducted locally for Bropdrop by Codex. The supplied historical model configuration is user-reported; exact backend routing for this investigation is unverified.
