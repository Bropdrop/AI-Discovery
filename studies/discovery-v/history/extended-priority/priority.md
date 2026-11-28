# Nonunit slopes and a modulo-twelve example

**Historical check, November 28, 2026.** The search located published results on formal implicit equations, prime-power Fuss–Catalan valuations and automatic zero sets. It located no independent earlier statement of the complete bounded-degree criterion below, or of the specific degree-twelve example and its unbounded-degree family. Both are elementary applications of older ingredients. The search leaves priority open. [Dated queries and primary-source checks](evidence.json)

## What the criterion adds

Let $S=xP(S)$ over $\mathbb Z/m$, where $m,d>1$, $P(Y)=c+\sum_{j=1}^d a_jY^j$, and integer representatives are chosen. Write $R_0=0$, $R_{k+1}=1+dR_k$, $q=m/\gcd(m,c)$ and $w=a_dc^{d-1}$. The support of $S$ is precisely $\{R_k:k\ge1\}$ if and only if the following three conditions hold together.

1. $q>1$.
2. $a_jc^{j-1}\equiv0\pmod q$ for every $1\le j<d$. Equivalently, $a_jc^j\equiv0\pmod m$.
3. $q=pu$ for some prime $p$ with $p\nmid w$, $u\mid w^2$ and $d=p^r$ for $r\ge1$.

The normalization uses no division by the possibly nonunit $c$. Define $Q(Y)=1+\sum_{j=1}^da_jc^{j-1}Y^j$ and solve $T=xQ(T)$. Since $P(cT)=cQ(T)$, uniqueness gives $S=cT$. Integer cancellation gives $m\mid cz$ exactly when $q\mid z$. The support of $S$ therefore equals that of $T$ reduced modulo $q$. The criterion records exactly which intermediate coefficients can be invisible and applies the weighted criterion to the coefficient of degree $d$. For example, $m=24$ and $P=2+12Y+6Y^2+Y^3$ give $q=12$ and $w=4$. Both intermediate coefficients are nonzero modulo 24 but disappear after the indicated reduction.

Formal fixed-point recursion and substitution are classical, including formulations over arbitrary commutative rings. Stănică’s Lemma 5 gives the stronger exact $p$-adic order for the unweighted Fuss–Catalan coefficients at arity $p^r$, from which their support modulo $p$ follows. The bounded classification here combines that arithmetic with the reduced modulus, the intermediate-coefficient tests, and the cofactor condition. [Sokal, §3](https://arxiv.org/abs/0902.0069) · [Gessel, Theorem 2.1.1](https://arxiv.org/abs/1609.05988) · [Stănică, Theorem 4 and Lemma 5](https://arxiv.org/pdf/math/0010148)

## How far the degree bound can fail

Modulo 12, $P(Y)=1+8Y^3+6Y^{12}$ gives exactly the positive ternary repunits. Modulo three, Frobenius gives $S=x+2xS(x^3)$, with support $1,4,13,40,\ldots$. Modulo four the solution is $x+2x^{13}$, whose two supported indices already belong to that set. The Chinese remainder theorem takes the union of the two supports. Replacing 12 in the **exponent** by any $e>3$ for which $e+1$ is a ternary repunit gives drivers of arbitrarily high degree. The specific construction supplies sharp evidence for the role of bounded degree. Frobenius, square-zero simplification and Chinese remaindering are classical. [Chinese remainder theorem](https://wstein.org/books/ant/ant/ch_crt.html)

In base three the positive repunits have the regular language consisting of one or more digits 1. Christol–Kamae–Mendès France–Rauzy relate algebraic series over finite fields to automatic coefficients. Adamczewski–Bell prove that the zero set of an algebraic series over a characteristic-$p$ field is $p$-automatic, and can be effectively determined. Rowland–Yassawi treat coefficient automata modulo prime powers. These results explain why automatic support arises and give methods for studying particular series. They do not, as stated, identify every bounded driver producing this particular language or give the modulo-twelve family. [Christol et al.](https://doi.org/10.24033/bsmf.1926) · [Adamczewski–Bell, Theorems 1.4 and 1.5](https://doi.org/10.1007/s00222-011-0337-4) · [Rowland–Yassawi](https://arxiv.org/abs/1310.8635) · [Prime-power extensions](https://arxiv.org/abs/2408.00750)

The audit records 28 web queries, five arXiv metadata queries and four MathOverflow/Mathematics Stack Exchange queries. The nine direct index queries returned zero records. Searches included the reduction, alternate terminology for annihilators and implicit series, the numerical support, the explicit polynomial and automatic-series references. A formula in an unindexed proof could escape all these queries. [Structured evidence](evidence.json)
