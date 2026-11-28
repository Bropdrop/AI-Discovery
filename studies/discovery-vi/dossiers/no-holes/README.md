# Composite repunit rigidity

Every unbounded solution of $S=xP(S)$ over $\mathbb Z/m$, with support contained in the positive base-$d$ repunits, occupies all those repunits. A prime divisor of the effective modulus sees them all in the original coefficients, with an explicit geometric amplitude. The polynomial degree and the constant slope can be arbitrary. [Proof and examples](no-holes.md) · [Formal endpoint](lean/CompositeRepunitNoHoles.lean)

## Reproduction

From this directory run

```sh
python replay.py --project /path/to/formal-conjectures --bin /path/to/lean-4.33.1/bin
python tests/check_examples.py
sha256sum -c SHA256SUMS
```

Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, including the pinned Mathlib cache at `0df444a360eaa60ab8c11dca51a86af692955474`. The replay rebuilds six standard Mathlib source modules and the entire 36-module local proof closure in a fresh temporary directory. It rejects extra axioms and proof placeholders, audits the transitive dependencies of every locally owned theorem, and runs the standalone kernel checker on each of the 36 local modules. The 34 imported project source files are included byte-for-byte. [Transcript](verification/full-kernel.txt)

This local work was prepared for Bropdrop by Codex. Historical priority is undetermined.
