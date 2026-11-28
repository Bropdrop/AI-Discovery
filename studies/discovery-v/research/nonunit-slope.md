# Positive repunit support with any binomial slope

Let $m,d>1$. The equation $S=x(c+aS^d)$ has a unique solution over $\mathbb Z/m\mathbb Z$ for every pair of residues $c,a$. Choose nonnegative integer representatives, and set

$$
q=\frac{m}{\gcd(m,c)},\qquad w=ac^{d-1}.
$$

The positive indices $n$ with $[x^n]S\ne0$ are exactly $1,1+d,1+d+d^2,\ldots$ if and only if $q>1$ and there exist a prime $p$ and integers $u,r\ge0$ satisfying

$$
q=pu,\quad p\nmid w,\quad u\mid w^2,\quad d=p^r .
$$

If $q=1$, the entire series is zero. For example, $m=24,d=3,c=2,a=1$ gives $q=12$, $w=4$, and $(p,u,r)=(3,4,1)$. Thus both the original slope and the normalized weight can be nonunits, even when the reduced modulus is composite. [Lean classification and examples](../lean/NonunitBinomialSupport.lean) · [Kernel replay](../verification/nonunit-binomial.txt)

To prove the criterion, let $A=1+xA^d$ over the natural numbers. Its coefficients are the Fuss–Catalan numbers of arity $d$. A direct substitution gives
$$
S(x)=cxA(wx^d),\qquad [x^{dn+1}]S=cw^n[x^n]A,
$$
and all other coefficients vanish. The substitution uses the identity $cw=ac^d$, so it applies to every slope. The divisibility test $m\mid cz$ is equivalent to $q\mid z$. The unscaled repunit index $n$ maps to the next repunit $dn+1$. The classification now follows by applying the weighted Fuss–Catalan criterion at modulus $q$. If $q=1$ then $m\mid c$, and the zero series satisfies the equation uniquely.

The source proves the binomial classification for all coefficient representatives. It complements the unit-slope classification for arbitrary bounded polynomial drivers. With a zero-divisor slope other polynomial terms can become invisible, as the modulo-six two-driver example shows. The first 180 coefficients in four finite illustrations were computed independently by Cauchy products in the original ring. [Computation](../verification/check_nonunit.py) · [Sample output](../verification/example-counts.txt)
