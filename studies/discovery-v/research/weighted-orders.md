# Exact prime orders from the weighted Fuss–Catalan equation

For $d\ge2$ and $t\in\mathbb Z$, the equation $B=1+txB^d$ has a unique integer power-series solution. Its $n$-th coefficient is
$$
b_n=t^n\frac{1}{(d-1)n+1}\binom{dn}{n}
=t^n\frac{1}{dn+1}\binom{dn+1}{n}.
$$
The Lean proof starts at that defining equation. It identifies the coefficients with the earlier formal definition of the Fuss–Catalan numbers, treats negative and zero weights, and separately proves existence and uniqueness over the natural numbers for natural weights. This is a formal treatment of the classical weighted Fuss–Catalan formula and its valuation consequences. [Weighted ballot proof](../lean/WeightedFussBallot.lean) · [Source-level orders and uniqueness](../lean/WeightedFussOrders.lean) · [Gessel, *Lagrange inversion*](https://doi.org/10.1016/j.jcta.2016.06.018)

For any nonzero $t$, every coefficient is nonzero. For every prime $p$ its order is
$$
v_p(b_n)=n\,v_p(t)+v_p\binom{dn}{n}-v_p((d-1)n+1).
$$
Over $\mathbb Z$, $v_p$ takes the order of the absolute value. The Lean proof first proves equality after adding the denominator valuation to the left. This ensures the reported natural-number subtraction is exact.

Writing $s_p$ for the sum of the base-$p$ digits gives a formula containing no factorial or binomial:
$$
(p-1)v_p(b_n)+s_p(dn)+1=
(p-1)n\,v_p(t)+s_p(n)+s_p((d-1)n+1).
$$
Consequently $p^e\mid b_n$ if and only if replacing $v_p(b_n)$ on the left by $e$ makes the left hand side at most the right hand side. This holds at index zero and even when $p$ divides both the weight and the denominator. At $d=2$, $t=-2$, $n=3$, the coefficient is $-40$. At $p=2$ the weight contributes three, the binomial contributes two and the denominator removes two. Omitting the denominator incorrectly predicts order five. At $t=0$ the unique series is $1$, and the nonzero-weight theorem’s finite valuation assertion for positive indices no longer applies. [Exact digit and divisibility tests](../lean/WeightedFussOrders.lean) · [Kummer and Legendre formulas](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/binomial.html)

## Derivation from the source equation

Multiplication of the defining equation by $B^m$ gives
$$
[x^{n+1}]B^{m+1}=[x^{n+1}]B^m+t[x^n]B^{m+d}.
$$
Induct first on the coefficient degree and then on the exponent of $B$. At positive degree $n$, Pascal’s identity verifies
$$
[x^n]B^m=t^n\left(\binom{dn+m-1}{n}
 -(d-1)\binom{dn+m-1}{n-1}\right)
$$
for every $m\ge0$. At $m=0$ the two binomial terms cancel by the adjacent-coefficient identity. The constant coefficient of $B^m$ is one. Setting $m=1$ and multiplying by $(d-1)n+1$ gives the division-free identity used by the valuation proof. For existence, rescaling the unweighted fixed point by $x\mapsto tx$ gives the required series. Its coefficient identity determines at most one integer solution. Mapping natural numbers into integers gives the natural-number result.

The digit-sum form follows by applying Legendre’s factorial valuation to the binomial and the base-$p$ increment identity
$$
s_p(k+1)+(p-1)v_p(k+1)=s_p(k)+1
$$
at $k=(d-1)n$. This uses the previously verified carry identities. The result supplies exact local divisibility data for the same family that appears in the weighted repunit-support paper. The classification of complete support modulo a composite modulus also requires the inverse and Chinese remainder arguments in that paper. [Classical prime-power Fuss–Catalan results](https://arxiv.org/abs/math/0010148)

The independent script computes the solution through degree 45 by repeated integer convolution, including negative and zero weights. It compares 2,576 coefficients, 13,248 valuation values, and 39,744 prime-power thresholds against the formulas. The universal results are the Lean theorems. [Test](../verification/check_orders.py) · [Transcript](../verification/weighted-orders-tests.txt)
