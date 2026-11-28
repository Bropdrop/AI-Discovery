# Exact signed Catalan congruences for OEIS A186997

[Four-page manuscript](signed-residuals.pdf) · [LaTeX source](signed-residuals.tex)

The manuscript derives both exact signed orders from Hanna’s quartic and proves the exceptional case at $h=3$. The two formulas first appeared in this project’s Discovery IV research note. The earlier manuscript on Bala’s conjectures remains a separate source. [Discovery IV research note](https://github.com/Bropdrop/AI-Discovery/blob/3044e70a63ba1ac106d5c50f94761af2780886f3/studies/discovery-iv/arithmetic/next-binary-order.md) · [Base manuscript](https://github.com/Bropdrop/AI-Discovery/blob/3044e70a63ba1ac106d5c50f94761af2780886f3/publications/a186997/a186997.pdf)

## Reproduction

From this directory, run the following commands.

```sh
sh build.sh
python3 -B check.py
```

The PDF build uses pdfLaTeX, the AMS article class, Latin Modern, microtype, geometry and hyperref. The script fixes the timestamp and locale, suppresses variable PDF identifiers, builds twice in a temporary directory and fails on unresolved references or overfull boxes. Under pdfTeX 1.40.26 from TeX Live 2025/dev on Debian, two independent clean builds produced the same SHA-256 digest.

```text
8f8ba6fa79ed610eafcb81b17e0557453d7099f234f0d2b22a746e62f849f7cc  signed-residuals.pdf
```

The Python computation needs only the standard library. It compares Hanna’s original recurrence with Mathar’s D-finite recurrence for all coefficients through degree 256, checks 4,096 signed valuations through $h=2048$, and evaluates the tied-pair identity as an exact rational number at 99 indices. The theorem itself has a proof for every index in the manuscript. [Verification output](verification.txt) · [OEIS source of Mathar’s recurrence](https://github.com/oeis/oeisdata/blob/ba8580c292f2c51dd0dc3ae2f3ba052c7f17c7d3/seq/A186/A186997.seq)

The source-level Lean theorem identifies the unique integer solution of Hanna’s quartic and proves both residual laws and nonvanishing for every positive index. Its 14-module closure passed an independent kernel replay and a transitive audit of 345 declarations. [Formal correspondence](formal-correspondence.md) · [Lean theorem](../../studies/discovery-v/lean/A186997SignedResolution.lean) · [Component transcript](full-kernel.txt)
