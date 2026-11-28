# Dyadic Catalan truncations of A186997

The principal theorem determines the exact 2-adic truncation error at every cutoff $2^e\ge2$ for the actual series $A=1+xA^3+x^2A^4$. The cutoff must be smaller than half the total degree, rounded down. Review the [proof, formula and counterexamples](research/dyadic-truncations.md), [Lean theorem](lean/A186997DyadicResolution.lean), [kernel transcript](verification/full-kernel.txt) and [independent checks](verification/independent-tests.txt).

## Replay

Use Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The formal-conjectures checkout must be at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and built package oleans. From this folder run

```sh
python replay.py --upstream-lean dependencies --ballot-lean dependencies \
    --project /path/to/formal-conjectures --bin /path/to/lean-4.33.1/bin
python tests/check_dyadic.py
sha256sum -c SHA256SUMS
```

The five pre-existing local source dependencies are copied byte-for-byte. The three new modules compile from source in a fresh temporary directory. The replay scans all local sources, rejects custom axioms, checks transitive axiom dependencies of every local theorem, and invokes the separate kernel checker for every module. The tracked original run used the prior local source directories. [Source dependency manifest](verification/dependencies.sha256)

The independent integer tests compute the source series by convolution, the Catalan correction terms by exact binomial division, and all reported orders directly. The all-prime neighboring-term ratio in the article has a written factorial proof. The formal hierarchy concerns the prime 2. Research conducted for Bropdrop locally by Codex. The supplied historical model configuration is user-reported, and the exact backend routing of this investigation is unverified.
