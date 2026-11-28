# Exact 2-adic valuations for OEIS A186997

Let $A(x)=\sum_{n\ge0}a_nx^n$ be the unique integer power series satisfying Paul D. Hanna’s equation $A=1+xA^3+x^2A^4$. Every coefficient is nonzero. For the Catalan numbers $C_n=\binom{2n}{n}/(n+1)$ and the usual 2-adic order $v_2$, Peter Bala’s two conjectures take the form

$$
v_2(a_{2n+1})=v_2(C_{2n+1})=v_2(C_n)\quad(n\ge0),\qquad
v_2(a_{2n})=3+v_2(C_{n-2})\quad(n\ge2).
$$

The first coefficients are $1,1,4,19,104$. In particular the odd-index formula includes $a_1=1$, and the even-index formula begins at $a_4=104$. The standalone entry point proves the two assertions for every solution of the defining equation and supplies a separate existence-and-uniqueness theorem. [Lean statement and proof](lean/A186997.lean) · [Mathematical proof](research/a186997.md) · [OEIS entry](https://oeis.org/A186997)

## Independent replay

Install the version in `lean-toolchain` with elan; use Git and Python 3.9 or later. From the package directory run

```sh
lake build A186997
python3 -I verify.py
sha256sum --check SHA256SUMS
```

Lake resolves the packages in the included lockfile. The first build may need the network to obtain public dependencies. With an existing Lake project containing the locked dependency checkouts and their compiled Mathlib modules, the proof replay also works offline:

```sh
python3 -I verify.py --dependencies /path/to/pinned-lake-project
```

The verifier checks the compiler commit and all nine package revisions, recompiles the six original project modules and the standalone entry point into an empty temporary directory, audits transitive theorem axioms, and runs `leanchecker` on every project module. The completed replay used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. [Verification transcript](verification/clean-replay.txt) · [Axiom-audit source](verification/Audit.lean) · [Dependency lock](lake-manifest.json)

## Sources and credit

Hanna introduced A186997 in 2011. Peter J. Cameron and Volkan Yildiz analyzed its truth-table interpretation and generating function. Yildiz proved the earlier parity criterion. Peter Bala recorded the two exact valuation conjectures on August 2, 2016. The proof uses the classical binary valuation of Catalan numbers, discussed by Emeric Deutsch and Bruce Sagan. The linked research note gives the power-series factorization and the arithmetic estimates distinguishing the terminal term in the coefficient expansion. [Bala’s OEIS revision](https://oeis.org/history/view?seq=A186997&v=51) · [Cameron and Yildiz](https://arxiv.org/abs/1106.4443) · [Yildiz’s parity result](https://arxiv.org/abs/1106.5187) · [Deutsch and Sagan](https://arxiv.org/abs/math/0407326)

The six original Lean modules and the written proof were copied byte-for-byte from Bropdrop’s public AI-Discovery commit `1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d`. The six modules are the full local import closure of the public `A186997Resolution.lean`. The package adds a freestanding theorem interface, Lake configuration, and replay files. The public repository attributes preparation of its research snapshot to Codex under Bropdrop’s authorization. [Public sources at the exact commit](https://github.com/Bropdrop/AI-Discovery/tree/1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d/studies/governed-discovery/lean) · [Public written proof](https://github.com/Bropdrop/AI-Discovery/blob/1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d/studies/governed-discovery/research/a186997.md) · [Source digests](upstream-sources.sha256) · [Upstream provenance](https://github.com/Bropdrop/AI-Discovery/blob/1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d/PROVENANCE.md)
