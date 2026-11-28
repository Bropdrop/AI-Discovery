# Manuscripts for mathematical review

| Manuscript | Main contribution | Review material |
|---|---|---|
| Identifying polynomial implicit series from their coefficients and repunit support | All-degree inverse theorem over prime fields, full repunit support over composite moduli, coefficient identification with zero divisors and an explicit finite test | [PDF](identifiability.pdf) · [LaTeX](identifiability.tex) · [Lean finite-prefix iff](../../studies/discovery-vi/lean/PurePrefix.lean) · [Priority assessment](../../studies/discovery-vi/history/repunit-containment-priority.md) |
| Dyadic Catalan truncations of OEIS A186997 | Exact valuations after retaining a dyadic number of correction terms, with explicit odd-prime and non-dyadic failures | [PDF](dyadic-truncations.pdf) · [LaTeX](dyadic-truncations.tex) · [Lean](../../studies/discovery-vi/lean/A186997DyadicResolution.lean) · [Counterexamples](../../studies/discovery-vi/lean/A186997PrimeCounterexamples.lean) |
| Original weighted repunit manuscript | Prior fixed-degree and weighted classification, with its published assumptions and modulo-12 boundary family | [Original PDF](../weighted-repunit-support/weighted-support.pdf) · [Independent review questions](../../studies/discovery-vi/review/weighted-support-review.md) |
| Original A186997 signed-residual manuscript | Source identities and the first signed refinements of Peter Bala’s conjectures | [Original PDF](../a186997-residuals/signed-residuals.pdf) · [Independent review questions](../../studies/discovery-vi/review/signed-catalan-review.md) |

The project used Codex to derive and formalize the results and draft these manuscripts. External human review and independent priority assessment are pending. A responsible human author would need to assess and disclose AI participation under the chosen venue’s current policy. The release documents the roles of earlier authors. [Prospective reviewers and venue criteria](../../studies/discovery-vi/review/reviewers-and-venues.md)

Run `sh publications/review-vi/build.sh` from the repository root to regenerate both new PDFs with pdfLaTeX. The build fixes the document timestamp and removes variable trailer metadata.

## Points for an independent reader

1. In the repunit theorem, try allowing a general algebraic series in place of the solution of $S=xP(S)$. The series $U=x+x^3U^4$ in characteristic two tests exactly this change. Trace the degree descent with missing coefficients permitted at every intermediate tail.
2. At a nonunit slope, reduce the normalized source modulo $q=m/\gcd(m,c)$ before identifying a surviving prime. Check independently that $p\nmid c$ follows from the forced degree and that the stated residue concerns the original coefficients.
3. The finite prefix bound depends on the actual driver. Check the reversal of digit reading, canonical representation of positive integers, input zero, and the distinction between strict $n<K$ and inclusive $n\le dK+1$. The numerator-box estimate gives a proof of termination. Practical runtimes are measured separately. [Full prefix theorem](../../studies/discovery-vi/dossiers/prefix/README.md)
4. In the dyadic result, take $h=L+1$ so the first omitted term is the last correction term. Check its sign against the raw coefficient and the $N-1$ indexing. Then try $L=1$, $p=3$ and $p=5$ using the exact source-level certificates. [Refutation certificates](../../studies/discovery-vi/lean/A186997PrimeCounterexamples.lean)
5. Compare the two inverse proofs with the sparse intersection results of Albayrak and Bell, the prime-power diagonal machines of Rowland and Yassawi, and the classical additive-subgroup argument. The literature dossier records exact overlaps and search limits. [Priority dossier](../../studies/discovery-vi/history/all-degree-priority.md)
