# Three formal counterexamples for A186997 truncations

For the unique solution of $A=1+xA^3+x^2A^4$, the following exact residues disprove direct extensions of the dyadic Catalan truncation theorem. The signed residual adds the first $L$ positive Catalan correction terms to $a_{2h+r-1}$. The last two columns give exact valuations.

| Prime | $h$ | $r$ | $L$ | First omitted term | Actual residual | Term order | Residual order |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 1 | 2 | 18,304 | 164,736 | 0 | 2 |
| 5 | 4 | 0 | 2 | 2,640 | 24,816 | 1 | 0 |
| 2 | 3 | 1 | 1 | 384 | 3,840 | 7 | 8 |

When $h=L+2$ the two remaining terms give $E_L=t_1-t_2$ in the increasing-$k$ numbering, since the raw coefficient is $2t_1$. The exact integer values come from the proved ballot identity, the Catalan numbers, and the defining source equation. [Lean theorems](lean/A186997PrimeCounterexamples.lean) · [Clean replay](verification/full-kernel.txt)

With the pinned Lean 4.33.1 installation and formal-conjectures plus its dependencies, run

```sh
python replay.py --project /path/to/formal-conjectures --bin /path/to/lean-4.33.1/bin
sha256sum -c SHA256SUMS
```

The eight previous local dependencies are copied byte-for-byte. The replay checks both Git pins, compiles nine modules from source, checks for forbidden proof constants and transitive axioms, and invokes the separate Lean kernel checker.
