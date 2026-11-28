# The next power of two after the leading term in A186997

Let $A=1+xA^3+x^2A^4$, $a_n=[x^n]A$, $C_j=\binom{2j}{j}/(j+1)$ and $v=v_2$. The leading contribution to $a_{2h-1}$ in its Catalan expansion is $-C_{h-1}$, and the leading contribution to $a_{2h}$ is $-4hC_{h-1}$. The following formulas give the **exact** residual valuation after removing these terms. They refine a valuation of each individual $a_n$ to a signed congruence modulo a power depending on the index.

For every $h\ge2$,
$$
v(a_{2h-1}+C_{h-1})=v(C_{h-1})+1+v\big(h(h-1)\big).
\tag{1}
$$
At $h=1$ the sum is $a_1+C_0=2$. Put $L=4hC_{h-1}$. For all $h\ge1$,
$$
v(a_{2h}+L)-v(L)=
\begin{cases}
1 & h=1\text{ or }h\text{ even},\\
5 & h=3,\\
3+v(h^2-1) & h\ge5\text{ odd}.
\end{cases}
\tag{2}
$$
For example $a_3+C_1=20$ has exact order two, $a_6+12C_2=3840$ has exact order eight, and $a_{10}+20C_4=7{,}581{,}184$ has exact order nine. Exactness means that raising the asserted modulus by one more power of two fails at every displayed index. [Original sequence](https://oeis.org/A186997) · [Independent recurrence tests](check_next_order.py)

## The common coefficient expansion

With $C(z)=1+zC(z)^2$, put $u=xC(2x)$, $V=u^2C(u^2)$ and $f=u-V$. The equations $u=x+2u^2$, $V=u^2+V^2$ give $f^2+(1-2u)f=x$. Squaring and eliminating $u$ gives $f^4+f^3-xf+x^2=0$. For example set $K=f^2+f-x=2uf$ and expand $K^2-fK+2xf^2=0$. Since $f$ starts with $x$, this identifies $f/x$ with the unique source series $A$. This construction also occurs in the earlier work on truth tables. [Cameron and Yildiz](https://arxiv.org/abs/1106.4443)

Write $N=2h+r$ with $r\in\{0,1\}$ and $h\ge1$. Expanding $f=u-\sum_{k\ge1}C_{k-1}u^{2k}$ gives
$$
a_{N-1}=U_N-\sum_{\ell=0}^{h-1} T_\ell,\qquad
U_N=2^{N-1}C_{N-1},\qquad
T_\ell=C_{h-\ell-1}\,2^{2\ell+r}[z^{2\ell+r}]C(z)^{2(h-\ell)} .
\tag{3}
$$
Here $\ell=0$ is the leading summand. Lagrange inversion applied to $C-1=z(1+C-1)^2$ gives $[z^j]C^m=\frac{m}{2j+m}\binom{2j+m}{j}$ for positive $m$ and $j\ge0$. In particular $T_0=C_{h-1}$ for $r=0$ and $T_0=4hC_{h-1}$ for $r=1$. In both cases we need the least valuation in $U_N-\sum_{\ell=1}^{h-1}T_\ell$. [Gessel, *Lagrange inversion*](https://doi.org/10.1016/j.jcta.2016.06.018)

## Even degree $N=2h$

Write $(h)_j=h(h-1)\cdots(h-j+1)$ for a falling factorial. The Catalan recurrence gives
$$
\frac{C_{h-\ell-1}}{C_{h-1}}
=\prod_{i=0}^{\ell-1}\frac{h-i}{2(2h-3-2i)}.
$$
When $r=0$, the other coefficient in (3) is
$$
[z^{2\ell}]C^{2(h-\ell)}
=\frac{h-\ell}{h+\ell}\binom{2(h+\ell)}{2\ell}.
$$
Legendre’s binary digit-sum formula gives $v\binom{2b}{2c}=v\binom bc$. Replacing the binomial, and using $\binom{h+\ell}{\ell}/(h+\ell)=\binom{h+\ell-1}{\ell-1}/\ell$, gives for every $1\le\ell<h$
$$
v(T_\ell/T_0)=\ell+v((h)_{\ell+1})-v(\ell)+v\binom{h+\ell-1}{\ell-1}.
\tag{4}
$$
The term $\ell=1$ has excess $1+v(h(h-1))$. For $\ell\ge3$, one has $\ell-v(\ell)\ge2$. The falling factorial contains $h(h-1)$, so (4) is strictly larger. At $\ell=2$ the remaining extra factors include $(h-2)(h+1)$, which is even. This gives strictness there also. Writing $s(t)$ for the binary digit sum, $v(C_j)=s(j+1)-1$. Hence $v(U_{2h}/T_0)=2h-1$. For $h\ge2$ this exceeds $1+v(h(h-1))$ because just one of $h,h-1$ is even and its valuation is at most $h-1$. Consequently the $\ell=1$ term alone determines the residual, proving (1). [Binary factorial and binomial valuations](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/binomial.html)

## Odd degree $N=2h+1$

Now the coefficient in (3) is
$$
[z^{2\ell+1}]C^{2(h-\ell)}
=\frac{h-\ell}{h+\ell+1}\binom{2(h+\ell+1)}{2\ell+1}.
$$
Writing $X=h+\ell+1$, the last binomial is $\frac{2X}{2\ell+1}\binom{2X-1}{2\ell}$. The valuation of $\binom{2X-1}{2\ell}$ equals that of $\binom{X-1}{\ell}$, again by digit sums. Division by $T_0=4hC_{h-1}$ and the preceding Catalan product now give
$$
\begin{aligned}
v(T_\ell/T_0)
 &=\ell+v((h-1)_\ell)+v\binom{h+\ell}{\ell}\\
 &=s(\ell)+\sum_{i=1}^{\ell}v(h^2-i^2).
\end{aligned}
\tag{5}
$$
For the second line expand the binomial by its rising-factorial numerator and use $v(\ell!)=\ell-s(\ell)$. All factors are nonzero for $\ell<h$.

For even $h$ the first line gives exact excess one at $\ell=1$. For $\ell\ge2$ it gives at least two. Also $v(U_{2h+1}/T_0)=2h-1-v(h)$ by $v(C_j)=s(j+1)-1$. This exceeds one for $h\ge2$, proving the even-$h$ line of (2).

At odd $h\ge3$ the terms $\ell=1$ and $2$ in (5) tie at $1+v(h^2-1)$. They must be combined before applying the minimum-valuation argument. Substituting $\ell=1,2$ in (3) gives the two exact rational ratios
$$
\frac{2(h-1)(h+1)(2h+3)}{3(2h-3)},\quad
\frac{2(h-2)(h-1)(h+1)(h+2)(2h+3)(2h+5)}
{15(2h-5)(2h-3)}.
$$
Their sum is
$$
\frac{2(h^2-1)(2h+3)(2h^3+5h^2+2h-45)}
{15(2h-5)(2h-3)}.
\tag{6}
$$
For odd $h$ the cubic is $4\bmod 8$, using $h^2\equiv1$ and $h^3\equiv h\bmod8$. All displayed denominator factors are odd. Thus the sum of the tied terms has exact excess $3+v(h^2-1)$. Every $\ell\ge3$ in (5) includes the factors $h^2-1$ and $h^2-9$, the latter divisible by eight whenever $\ell<h$ and $h$ is odd. Together with $s(\ell)\ge1$ this gives at least $4+v(h^2-1)$.

Finally $v(U_{2h+1}/T_0)=2h-1$ at odd $h$. For $h\ge5$, one of $h-1,h+1$ has valuation one and the other is at most $h+1\le2^{h-2}$, giving $v(h^2-1)\le h-1$. Hence $2h-1>3+v(h^2-1)$. At $h=3$ the two-term sum has excess six and $U_7$ has excess five. At $h=1$, $a_2+4=8$. These finish (2). In particular a rule that retains just the next single summand predicts the wrong valuation at every odd $h\ge5$.

## Verification and historical scope

The two identities above have written proofs. The Python script compares their predictions through $h=320$ against coefficients rebuilt directly from the original quartic. It checks all 6,320 individual valuation identities for the two parity cases through $h=80$, the full integer coefficient decompositions there, and the exact rational cancellation (6). Run it with Python 3 from this directory.

    python3 -B check_next_order.py

The earlier A186997 Lean resolution proves Bala’s individual coefficient valuations and the underlying decomposition. This article’s two residual formulas have separate proofs above. Searches by OEIS identifier, Catalan congruences, the truth-table interpretation and the name of the conjecture’s author located the source valuation conjectures and the older generating-function and parity papers. They did not locate (1) or (2). This search does not certify priority. [2016 OEIS revision](https://oeis.org/history/view?seq=A186997&v=51) · [Yildiz’s parity theorem](https://arxiv.org/abs/1106.5187) · [Cameron and Yildiz](https://arxiv.org/abs/1106.4443) · [Test transcript](next-order-verification.txt)
