# Repunit support for weighted implicit series over finite residue rings

[Manuscript PDF](weighted-support.pdf) · [LaTeX](weighted-support.tex) · [Historical investigation](../../studies/discovery-v/history/priority-matrix.md)

For the unique solution of $B=1+t x B^d$ modulo $m$, the nonzero coefficients occur exactly at the base-$d$ repunits, including zero, if and only if $d=p^r$ and $m=pu$ where $p$ is prime, $p\nmid t$ and $u\mid t^2$. Here $m,d>1$. The paper proves the necessity, the sufficiency and the corresponding inverse classification for normalized polynomial drivers of degree at most $d$. One worked example gives exact support modulo 12. Another has degree 12 and shows that removing the degree bound admits nonbinomial drivers. [Weighted theorem](../../studies/discovery-v/lean/WeightedRepunit.lean) · [Polynomial theorem](../../studies/discovery-v/lean/WeightedSubstitution.lean) · [Unit constant extension](../../studies/discovery-v/lean/PointedUnitSupport.lean) · [Counterexample](../../studies/discovery-v/lean/BeyondDegreeBound.lean)

A separate source-level formalization proves the classical all-prime valuation formula for every nonzero integral weight, including negative weights. With $F_n=[x^n]B$, the exact order at a prime $p$ is

$$
v_p(F_n)=n v_p(t)+v_p\binom{dn}{n}-v_p((d-1)n+1).
$$

The kernel statement also proves nonvanishing. The digit-sum form handles denominator cancellation even when $p$ divides $(d-1)n+1$. [Closed form from the source series](../../studies/discovery-v/lean/WeightedFussBallot.lean) · [Exact order and prime-power test](../../studies/discovery-v/lean/WeightedFussOrders.lean)

Run `sh build.sh` in this directory to rebuild the manuscript with pdfLaTeX. Run the combined release verifier from the repository root to check the formal sources and audit their dependencies. [Verifier](../../studies/discovery-v/verification/replay_all.py)

The full polynomial criterion also covers zero and nonunit slopes. If $P(y)=\sum a_jy^j$, $c=a_0$ and $q=m/\gcd(m,c)$, the intermediate terms are invisible precisely when $a_jc^j=0$ modulo $m$ for $0<j<d$. The remaining test is $q>1$ and the weighted criterion modulo $q$ with weight $a_dc^{d-1}$. [Complete proof for every slope](../../studies/discovery-v/lean/NonunitPolynomialSupport.lean) · [Converse counterexamples of unbounded degree](../../studies/discovery-v/lean/BeyondDegreeFamily.lean)
