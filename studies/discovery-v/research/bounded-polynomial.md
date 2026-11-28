# Repunit support for every bounded polynomial driver

Let $m,d>1$, let $R=\mathbb Z/m\mathbb Z$, and let $P(Y)=\sum_{j=0}^d a_jY^j\in R[Y]$. Write $c$ for a nonnegative representative of $a_0$ and $S$ for the unique formal series satisfying $S=xP(S)$. Its coefficient of $x$ is $a_0$. Set
$$
q=\frac{m}{\gcd(m,c)},\qquad w=\widetilde a_d c^{d-1},
$$
where $\widetilde a_d$ is the ordinary least nonnegative representative of $a_d$.

**Theorem.** The support of $S$ is exactly the positive base-$d$ repunits $1,1+d,1+d+d^2,\ldots$ if and only if the following three conditions hold.

1. $q>1$.
2. $a_jc^j=0$ in $R$ for every $1\le j<d$.
3. There is a prime $p$ and there are nonnegative integers $u,r$ such that $q=pu$, $p\nmid w$, $u\mid w^2$, and $d=p^r$.

The degree bound permits $a_d=0$. With $q=1$ the solution is zero. These assertions include zero, unit, and zero-divisor slopes. [Formal theorem](../lean/NonunitPolynomialSupport.lean) · [Kernel replay](../verification/nonunit-polynomial.txt)

## Why the intermediate coefficients are weighted

Write $P(Y)=c+YH(Y)$ and set $Q(Y)=1+YH(cY)$. This step uses polynomial division by the indeterminate $Y$ after removal of the constant term. It works for every $c$. The normalized equation $T=xQ(T)$ has a unique solution. Direct substitution gives
$$
cQ(T)=c+cT H(cT)=P(cT),\qquad S=cT.
$$
For every $j\ge1$, $[Y^j]Q=a_jc^{j-1}$. Reduce $T$ and $Q$ modulo the divisor $q$ of $m$. For any coefficient represented by the integer $z$, the equivalence $m\mid cz\iff q\mid z$ shows that $S$ over $R$ and the reduced $T$ over $\mathbb Z/q\mathbb Z$ have identical supports. If $q>1$, the normalized bounded-driver theorem says that every intermediate coefficient of the reduced $Q$ vanishes and its top weight meets condition 3. The former says $q\mid\widetilde a_j c^{j-1}$, equivalently $m\mid\widetilde a_j c^j$. If $q=1$, then $a_0=0$ in $R$ and $S=cT=0$.

For $c$ a unit, condition 2 reduces to $a_j=0$ for all intermediate degrees. For $m=6$, $d=2$, $c=3$, and $P(Y)=3+2Y+Y^2$, it reduces to $2\cdot3=0$ modulo six. Here $q=2$, $w=3$, and $p=2,u=r=1$ satisfy the arithmetic condition. This driver and $3+Y^2$ both produce the same series $3x+3x^3+3x^7+3x^{15}+\cdots$. The weighted vanishing test explains why a nonzero intermediate term can be present. [Binomial special case and examples](nonunit-slope.md)

An independent finite check enumerated every coefficient vector for quadratic drivers modulo 2 through 9 and cubic drivers modulo 2 through 6. It computed the fixed series by ordinary Cauchy products in the original ring. Of the 4,298 cases, all 52 satisfying the criterion matched through degree 40, and each of the other 4,246 displayed a mismatching coefficient by that degree. [Test program](../verification/check_bounded_polynomial.py) · [Test output](../verification/bounded-polynomial-grid.txt)
