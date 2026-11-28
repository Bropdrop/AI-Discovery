# Independent review request · Repunit support for weighted implicit series

**Version under review.** Bropdrop, *Repunit support for weighted implicit series over finite residue rings*, November 28, 2026, release candidate v0.3.0-rc.1. The PDF has SHA-256 `c24bd355d001a738bed4cc373ef59d30a2bcd47aa9dbe6f8e402f7dd6d9fbb80`. We seek review of the exact iff statements over composite residue rings, their historical relationship to the published prime-power results, and the need for the polynomial degree bound. [PDF](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/publications/weighted-repunit-support/weighted-support.pdf) · [LaTeX](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/publications/weighted-repunit-support/weighted-support.tex) · [Project provenance](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/PROVENANCE.md)

## Statements to assess

Fix $m,d>1$ and define $R_0=0$, $R_{k+1}=1+dR_k$. Support means a coefficient is nonzero in $\mathbb Z/m$, even if it is a zero divisor.

- The unique $B=1+txB^d$ has support $\{R_k:k\ge0\}$ precisely when $m=pu$, $d=p^r$, $p\nmid t$ and $u\mid t^2$ for a prime $p$ and positive integers $u,r$.
- For $S=xP(S)$, $P(Y)=\sum_{j=0}^d a_jY^j$, take integer representatives and put $c=a_0$, $q=m/\gcd(m,c)$ and $w=a_dc^{d-1}$. Its support is $\{R_k:k\ge1\}$ precisely when $q>1$, every $a_jc^j$ vanishes modulo $m$ for $1\le j<d$, and the preceding arithmetic test holds with $(q,d,w)$ in place of $(m,d,t)$. With $c=1$ the intermediate coefficients vanish in the original ring, forcing a binomial. With $c=0$ in the residue ring the solution is zero.
- Over $\mathbb Z/12$, $P(Y)=1+8Y^3+6Y^{12}$ gives exactly the positive ternary repunits despite its extra high-degree term. Replacing the exponent $12$ by any $e>3$ for which $e+1$ is a ternary repunit gives examples of arbitrarily large degree. This is a boundary for the bounded-degree inverse theorem.

## Independent proof route and questions

1. Write $F=1+xF^d$ over $\mathbb Z$. Derive $[x^n]B=t^n[x^n]F$. If $F_2,\ldots,F_j$ vanish, check $F_{j+1}=\binom dj$ modulo the test modulus. Does the classical gcd of the entire interior Pascal row force the surviving coprime component to be a single prime, even when $m$ contains repeated factors? Independently trace where degree two forces $u\mid t^2$. [Stănică, Theorem 4 and Lemma 5](https://arxiv.org/pdf/math/0010148) · [Historical scope](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/history/priority-matrix.md)
2. Explain why all prime divisors of $m$ dividing $t$ would eventually kill every coefficient, contradicting the infinite target. Can one derive sufficiency by the Chinese remainder theorem while allowing the second component to contribute at degree one?
3. For arbitrary slope use $Q(Y)=1+\sum_{j\ge1}a_jc^{j-1}Y^j$. If $T=xQ(T)$ then $S=cT$, by $P(cY)=cQ(Y)$ and uniqueness. Does passing to modulus $q$ preserve exactly the zeros of $S$? Verify the reduction with $(m,d,c)=(24,3,2)$ and $P(Y)=2+12Y+6Y^2+Y^3$, where both intermediate terms vanish after reduction. Which steps require a unit?
4. Check the higher-degree example in the two components separately. Modulo three, Frobenius gives $S=x+2xS(x^3)$; modulo four, $S=x+2x^{13}$. Does the union argument prove equality of supports while allowing the actual nonzero values to change? Which written implications would fail over a field or for an unbounded driver?
5. Is the combined cofactor/annihilator classification already explicit in the literature? The formula for individual unweighted prime-power-arity valuations and its forward repunit support follow from Stănică. The authors do not claim those older results.

## Formal cross-check

| Part | Lean declaration |
| --- | --- |
| Existence and the actual weighted source equation | `GovernedDiscovery.WeightedRepunit.exists_unique_weighted` and `source_support_iff`. [Source](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/WeightedRepunit.lean) |
| Normalized bounded drivers | `GovernedDiscovery.WeightedRepunit.bounded_polynomial_support_iff`. Its normalized $S$ has positive repunits, while $B$ includes degree zero. [Source](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/WeightedSubstitution.lean) |
| Arbitrary slope and degree at most $d$ | `GovernedDiscovery.NonunitPolynomial.all_bounded_drivers_iff`. It quantifies the residues of all intermediate coefficients and uses the natural representative of the top coefficient for the arithmetic test. [Source](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/NonunitPolynomialSupport.lean) |
| Arbitrarily high-degree examples | `GovernedDiscovery.BeyondDegreeFamily.unbounded_nonbinomial_drivers`. [Source](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/BeyondDegreeFamily.lean) |
| Classical comparison over integer coefficients | `GovernedDiscovery.WeightedFuss.source_prime_order` gives the exact order at any prime for nonzero integer $t$. [Source](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/WeightedFussOrders.lean) |

The snapshot records a pinned replay with Lean 4.33.1. A reviewer can distinguish a failure of a mathematical implication, a mismatch of coefficient or support conventions, a known earlier formulation, and a reproducibility issue. The elementary classification in this packet is the v0.3 paper's claim; a general all-degree algorithm is a separate research question. [Replay](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/verification/anonymous-full-replay.txt)
