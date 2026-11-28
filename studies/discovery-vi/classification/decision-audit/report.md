# Independent audit of the arbitrary-degree repunit decision procedure

On 28 November 2026, the decision procedure agreed with the previously proved bounded-degree criterion in all **19,306** cases tested, including 46 affirmative cases. Across the full test, every one of the **19,334 negative witnesses** exhibited the reported discrepancy. All three indices in each of **11,747 pumping certificates** had independently verified nonzero coefficients in the reported component. The largest pumped index was 28,697,814. The audited source had SHA-256 `d66fef3c97b51ec179b0ff3cdff40a2092909f6fa1de55fffefd9137d6a58c0f`.

## Independent coefficient calculations

Write the unique solution as \(S=xP(S)\), with \(s_0=0\). For small indices the first oracle computed genuine integer coefficients, reducing only at comparison time. At stage \(n\), it set \(s_n=\sum_j P_j[x^{n-1}]S^j\) and extended the necessary powers by Cauchy products. This gave 88,592 comparisons for the complete grid of degree-at-most-two polynomials over the moduli 2, 3, 4, 5, 7, 8 and 9, at indices 0 through 48. The tests also checked invariance under zero padding at all 24,347 reachable states represented in this grid.

For large indices the second oracle used ordinary univariate multiplication. Lagrange inversion and differentiation give the integral identity, for \(n>0\),
\[
s_n=[z^{n-1}]P(z)^n-[z^{n-2}]P'(z)P(z)^{n-1}.
\]
Indeed, the second term is \((n-1)/n\) times the first. This polynomial identity over the integers extends to every integral choice of the constant coefficient, including zero. It uses no modular division. To extract \([z^k]P^e\) modulo \(p^a\), put \(M=p^{a-1}\) and write \(e=b+M\sum_i e_ip^i\) with \(0\le b<M\). Frobenius modulo \(p\), followed by \(a-1\) successive raisings to the \(p\)th power, gives
\[
P(z)^{Mp^i}\equiv P(z^{p^i})^M\pmod{p^a}.
\]
The oracle combined the small univariate factors \(P^b\) and \(P(z^{p^i})^{Me_i}\) by carrying their degrees in base \(p\). It did not invoke the audited bivariate automaton or any helper of that implementation. This calculation also agreed with ordinary integer Cauchy products at 18,080 positions in the exhaustive coefficient grid.

## Decision and certificate coverage

| Declared driver degree at most | Moduli | Target bases | Enumeration |
| --- | --- | --- | --- |
| 2 | 2 through 7 | 2, 3, 4, 6, 8 | Every coefficient tuple |
| 2 | 8, 9, 10, 12 | 2, 3, 6 | Every coefficient tuple |
| 3 | 2 through 5 | 3, 4, 5 | Every coefficient tuple |
| 4 | 2 and 3 | 4, 6 | Every coefficient tuple |

The comparison used a separate transcription of `GovernedDiscovery.NonunitPolynomial.all_bounded_drivers_iff`. Given \(c=P(0)\), set \(q=m/\gcd(m,c)\) and \(w=P_dc^{d-1}\). Require \(q>1\), \(m\mid P_jc^j\) for every \(0<j<d\), and \(d=p^r\) with prime \(p\mid q\), \(p\nmid w\) and \(q/p\mid w^2\). All 46 affirmative grid decisions also matched the integer coefficients through index 72. [Bounded-degree theorem](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/NonunitPolynomialSupport.lean)

- The 19,334 verified negative witnesses fell into 12,414 foreign-component extra coefficients, 4,509 balanced-product mismatches and 2,411 missing repunits after a finite union. The 11,747 displayed pump triples also satisfied the exact common-ratio gap identity. For finite-component listings the audit checked every entry and all possible omissions through index 48.
- Three fixed random seeds (19, 271828, 20261128) supplied 18 signed drivers each, with degree at most seven before padding. Each case used indices 0 through 75 and four further indices, including \(p^{42}+1\) and a draw below \(2^{72}\). The largest observed coefficient automaton had 10,134 states. Five additional cases tested 500 coefficients over moduli 16, 25, 27 and 49. Ten further decisions included composite moduli with three or four distinct prime factors.
- For \(P=1+8Y^3+6Y^e\) modulo 12, the program accepted \(e=12,39,120\) and rejected \(e=11,38,119\) with witnesses 12, 39 and 120. Modulo 3 the support is all ternary repunits. Modulo 4 the solution is \(x+2x^{e+1}\). This supplies an independent yes/no criterion for the six unbounded-degree fixtures. The audit sampled affirmative answers around repunits out to length 19 and checked a signed zero-padded presentation through the actual CLI.
- Synthetic coefficient machines isolated six finite-language cases with zero padding, ten infinite-language cycle cases and six finite-union repairs or corruptions, including duplicate repair entries. Both modes of the same-primary pair comparison also matched 706 direct linear-driver orbit calculations, including all 546 reported witnesses.

These are computational checks at stated parameters. Arbitrary-degree termination and universal mathematical correctness require separate arguments. The audit originally identified a loop for a negative index in the coefficient accessor. The revised source rejects negative indices and radices below two before digit conversion. Tests exercise two negative indices through both the digit reader and its coefficient caller, and invalid radices −3, 0 and 1 through the digit reader, numeral decoder and repunit predicate. There are 29 invalid-input checks including the original modulus and prime-power cases.

## Reproduction

Use Python 3.12 and a checkout containing the pinned decision procedure. Change to this audit directory and run

```sh
python3 -B audit.py --source /path/to/checkout/studies/discovery-vi/classification/repunit_decision.py
```

The script uses the Python standard library. Its JSON output records the source digest, seed-specific timings, witness counts, peak resident memory and elapsed wall time. The run completed on one process. [Recorded result](results.json) · [Audit script](audit.py)
