# Transferring exact prime-power orders through formal composition

Let $p$ be prime. Write $s(n)$ for the sum of the base-$p$ digits of $n$ and $v$ for $v_p$, with $v(0)=+\infty$. Fix $H(z)\in 1+z\mathbb Z[[z]]$, an integer $\lambda$ with $e=v(\lambda)\ge1$ finite, and integers $b_h$ with $v(b_h)=s(h)-1$ for every $h\ge1$. Put
$$
u=xH(\lambda x),\qquad W=\sum_{k\ge1} b_k u^{pk}.
$$
For $h\ge1$ and $0\le r<p$ put $N=ph+r$. The following gives an exact criterion on the first digits of $H$.

* If $r=0$, then $v([x^N]W)=s(h)-1$.
* If $0<r<p$, then $v([x^N]W)\ge er+s(h)+v(h)$. Equality holds **if and only if** $[z^{r-1}]H'(z)/H(z)$ is nonzero modulo $p$. For fixed $r$ the criterion works simultaneously for every $h$.

In particular $H=(1-z)^{-1}$ and $H=1+z$ give equality on every residue, since the coefficients of their logarithmic derivatives are respectively $1$ and alternating signs. A different choice, the Catalan series $C=1+zC^2$, also admits a complete formula. For **odd** $p$ and every $1\le r<p$,
$$
v([x^{ph+r}]W)=er+s(h)+v(h)+[2r\ge p]\bigl(1+v(h+1)\bigr),\qquad H=C.
\tag{1}
$$
The correction can grow without bound at a fixed nonzero residue. For example, take $h=p^j-1$ and $r=(p+1)/2$. The same logarithmic derivative that detects the failure of equality gives only its first bit of information; the additional carries determine the full correction.

## Separation of all earlier summands

Let $k=h-\ell$ and $j=p\ell+r$ for $0\le\ell<h$. The term at $k$ contributes $b_k\lambda^j[z^j]H^{pk}$. For positive $j$, formal differentiation gives
$$
j[z^j]H^{pk}=pk[z^{j-1}]H' H^{pk-1},
\tag{2}
$$
so the valuation of this power coefficient is at least $1+v(k)-v(j)$. If $0<r<p$, at $\ell=0$ the right-hand coefficient modulo $p$ is $[z^{r-1}]H'/H$. Indeed $H(z)^{ph}\equiv H(z^p)^h\bmod p$ has constant term one and has no term in degrees $1,\ldots,p-1$. This proves the criterion for the leading term.

Two elementary digit bounds suffice. First, $s(\ell)+v(\ell)\le\ell$ for $\ell>0$: write $\ell=p^d w$ with $p\nmid w$. Then $s(\ell)=s(w)\le w$ and $w+d\le p^d w$. Second, for $k\ge1$ and $\ell\ge0$,
$$
s(k+\ell)+v(k+\ell)\le s(k)+v(k)+s(\ell).
\tag{3}
$$
Set $h=k+\ell$. Legendre’s formula gives $s(k)+s(\ell)-s(h)=(p-1)v\binom h\ell$. The identity $k\binom h\ell=h\binom{h-1}{\ell}$ implies $v(h)-v(k)\le v\binom h\ell$. Together these prove (3), including when the difference on the left of the latter inequality is negative. [Kummer and Legendre background](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/binomial.html)

For $r=0$ the term at $\ell=0$ is exactly $b_h$. At $\ell\ge1$, subtract its order $s(h)-1$ from the lower bound (2). Using $j=p\ell$ gives
$$
ep\ell+s(k)-s(h)+v(k)-v(\ell)
\ \ge\ ep\ell-s(\ell)-v(\ell)
\ \ge\ (ep-1)\ell.
$$
For $r>0$, subtract the predicted order $B=er+s(h)+v(h)$ from (2). Since $p\nmid j$, (3) gives an excess of at least
$$
ep\ell+s(k)+v(k)-s(h)-v(h)
\ \ge\ ep\ell-s(\ell)\ \ge\ (ep-1)\ell .
$$
Thus every earlier term has strictly larger order than the leading scale. If the logarithmic derivative test fails, the leading term is also divisible by $p^{B+1}$, proving the converse.

## Extra Catalan carries

For $H=C$ and $p$ odd, the Catalan-power formula gives
$$
[z^j]C^{pk}=\frac{pk}{pk+2j}\binom{pk+2j}{j}.
$$
For $r>0$ the denominator is a $p$-unit. Kummer’s theorem counts the base-$p$ carries in adding $j=p\ell+r$ and $pk+j=ph+r$. If $2r\ge p$, there is a carry at the units position. It continues through every trailing digit $p-1$ of $h$, whatever the corresponding digits of $\ell$ may be. Their number is $v(h+1)$. Every summand therefore gains at least $1+v(h+1)$ over its previous bound. At $\ell=0$ there are exactly these carries: above the units digit the first addend has only zeros. When $2r<p$, the leading term has no carries. The earlier strict gap of $(ep-1)\ell$ therefore holds relative to the corrected scale (1), proving the equality.

## Consequences and scope

**Prime-power truncation.** At any $r$ let $B$ be the proved baseline ($s(h)-1$ for $r=0$, $er+s(h)+v(h)$ for general $r>0$, or the corrected order in (1)). Given $M\ge1$, the normalized coefficient $[x^N]W/p^B\bmod p^M$ is determined by the terms with $0\le\ell<h$ and $(ep-1)\ell<M$. Thus at precision $M$, at most $\lceil M/(ep-1)\rceil$ final terms suffice, uniformly in $h$.

**Converse from one residue class.** For an arbitrary integer sequence $b_1,b_2,\ldots$, the equations $v([x^{ph}]W)=s(h)-1$ for every $h\ge1$ hold exactly when $v(b_h)=s(h)-1$ for every $h\ge1$. To prove necessity, use induction on $h$. The coefficient is $b_h$ plus a sum involving only earlier $b_k$. Under the induction hypothesis these earlier terms have strictly greater valuation than $s(h)-1$, by the $r=0$ bound already proved. Subtracting them establishes the required valuation of $b_h$. The explicit $r=0$ term proves sufficiency.

**Outer sequences.** An exact binomial example is
$$
b_h=\frac{(ph)!}{p\,(h!)^p}.
$$
Legendre’s factorial formula gives $v((ph)!/(h!)^p)=s(h)$, proving integrality and the required valuation. Another example uses a formal infinite product
$$
1+p\sum_{h\ge1}b_h z^h=\prod_{j\ge0}\left(\sum_{d=0}^{p-1}p^d z^{d p^j}\right).
$$
Each degree has a unique digit choice, so $b_h=p^{s(h)-1}$. The product satisfies the recursive dilation equation obtained by removing its first factor and replacing $z$ by $z^p$ in the rest. Multiplying any outer coefficient by any integer coprime to $p$ preserves the hypotheses. At $p=2$, the Catalan choice $b_h=C_{h-1}$ works because $v_2(C_{h-1})=s_2(h)-1$.

**Returning the linear term.** For $f=u-W$, the same leading order holds whenever $e(N-1)>v([x^N]W)$, because $[x^N]u=\lambda^{N-1}[z^{N-1}]H$. At $p=2$, $H=C$, $\lambda=2$, $b_h=C_{h-1}$, this construction gives $f=xA$ for A186997, as shown in the separate binary note. At odd primes the displayed deformation changes the defining series. Its formula (1) should be distinguished from the density results for the fixed OEIS sequence itself.

The inequality comparing $u$ and $W$ cannot simply be omitted. At $p=3$, $H=C$, $\lambda=3$, $b_h=(3h)!/(3(h!)^3)$, the two degree-five coefficients are $[x^5]u=3^4 C_4=1134$ and $[x^5]W=2\cdot3^2[z^2]C^3=162$. Their difference has order five while $162$ has order four. At $p=2$ with $H=(1-z)^{-1}$, $\lambda=2$ and $b_1=1$, the degree-three coefficients of both $u$ and $W$ equal four, so cancellation can even be complete.

This is a written family theorem. The supporting verification constructs the integer series directly for 48 families and checks 2,856 coefficients, including alternating outer signs and negative scaling. The known ingredients include Kummer’s theorem, the logarithmic derivative and the Lagrange formula for powers of the Catalan series. These general inputs and the numerical checks establish no priority claim. [Direct composition tests](check_transfer.py) · [Test transcript](transfer-verification.txt) · [Binary residuals for A186997](next-binary-order.md) · [Odd-prime densities for A186997](odd-prime-densities.md)
