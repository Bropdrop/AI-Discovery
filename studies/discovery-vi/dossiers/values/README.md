# Discovery VI polynomial-driver values

For a polynomial $P$ over a commutative ring, the solution of $S=xP(S)$ is determined exactly by the formal polynomial $P(P(0)Y)$. Its first difference from another driver’s corresponding polynomial appears one degree later in the solution, with the same signed value. Over each $\mathbb Z/m\mathbb Z$ with $m>0$, a canonical polynomial representative is computed one coefficient at a time using greatest common divisors. [Proof, examples and algorithms](research/value-equivalence.md)

To replay the Lean proofs, use the public Discovery V studies directory and the pinned Lean 4.33.1 project with its built Mathlib imports. The script verifies the hashes in `verification/inputs.json`, stages 17 source modules in an empty build tree, audits all project theorem axioms and invokes `leanchecker` once per module.

```sh
python3 -I verify.py --studies /path/to/AI-Discovery/studies --project /path/to/formal-conjectures
python3 -I check_values.py
```

The finite grid reconstructs each solution directly from its source equation. [Kernel transcript](verification/clean-replay.txt) · [Independent grid](verification/canonical-grid.txt)
