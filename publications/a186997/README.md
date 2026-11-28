# Exact powers of two in A186997

[Read the three-page preprint](a186997.pdf) · [LaTeX source](a186997.tex) · [Proposed OEIS comment](oeis-contribution.txt) · [Standalone Lean package](formal-package/README.md) · [Historical qualification](../../studies/discovery-iv/history/A186997-priority.md)

Peter Bala posed the two exact-order questions in OEIS revision 51. The preprint proves the formulas from Paul D. Hanna’s defining equation. Its proof connects the truth-table index to the coefficient index and treats the initial terms explicitly. These materials are drafts for independent review.

To build the PDF with pdfLaTeX, run the following in this directory. The fixed Unix timestamp is November 28, 2026 at 00:00 UTC. The output directory keeps the intermediate TeX files together.

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1795824000 latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build a186997.tex
```
