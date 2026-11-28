# A formal proof of both signed corrections for A186997

Write $a_n=[x^n]A$ for the unique integer series $A=1+xA^3+x^2A^4$, $C_j=\binom{2j}{j}/(j+1)$ for a Catalan number, and $v=v_2$. The following exact orders cover every positive index.

| Sequence index | Signed quantity | Exact order |
|---|---|---|
| $2h-1,\ h\ge2$ | $a_{2h-1}+C_{h-1}$ | $v(C_{h-1})+1+v(h)+v(h-1)$ |
| $1$ | $a_1+C_0$ | $1$ |
| $2h,\ h=1$ or positive even $h$ | $a_{2h}+L$, where $L=4hC_{h-1}$ | $v(L)+1$ |
| $6$, corresponding to $h=3$ | $a_6+24$ | $8=v(24)+5$ |
| $2h$, odd $h\ge5$ | $a_{2h}+L$ | $v(L)+3+v(h-1)+v(h+1)$ |

The Lean theorem proves existence and uniqueness for the actual source equation, nonvanishing of every displayed residual, and all the valuation equalities. The separate universally quantified statements apply to any source solution. At a displayed exact order $V$, the residual equals $2^V\bmod 2^{V+1}$. For example $a_3+C_1=20$ has order two. Changing the sign gives $a_3-C_1=18$, of order one. [OEIS definition and Bala's conjectures](https://oeis.org/A186997) · [Main Lean theorem](../../studies/discovery-v/lean/A186997SignedResolution.lean)

## The last terms of the Catalan expansion

Let $H=1+zH^2$ be the Catalan series. Set $u=xH(2x)$ and $f=u-u^2H(u^2)$. The equations for these series imply $f^4+f^3-xf+x^2=0$. Since $f=x+O(x^2)$, this gives $f=xA$. The original source equation determines coefficients recursively. In degree $N=2h+r$, where $r=0,1$, the coefficient of $f$ is
$$
a_{N-1}=U_N-\sum_{\ell=0}^{h-1}T_\ell,\quad
U_N=2^{N-1}C_{N-1},\quad
T_\ell=C_{h-\ell-1}2^{2\ell+r}[z^{2\ell+r}]H^{2(h-\ell)}.
$$
The earlier A186997 resolution verified this identity from the source equation. Here $T_0=C_{h-1}$ for $r=0$ and $T_0=4hC_{h-1}$ for $r=1$. The new question is the order of $U_N-\sum_{\ell\ge1}T_\ell$. The formal proof also derives the ballot identity
$$
j[z^j]H^m=m\binom{2j+m-1}{j-1}\qquad(j\ge1).
$$
It uses the recurrence $H^{m+1}=H^m+zH^{m+2}$ and Pascal’s identity to obtain the difference of two binomial coefficients, including the boundary at $m=0$. Thus the ballot formula is proved inside Lean directly for this power series. [Ballot proof](../../studies/discovery-v/lean/A186997Ballot.lean) · [Cameron and Yildiz's generating-function treatment](https://arxiv.org/abs/1106.4443)

At even degree $N=2h$ the penultimate term has the factor $[z^2]H^{2k}=k(2k+3)$ with $k=h-1$. The adjacent Catalan identity in valuations is $v(C_{j+1})+v(j+2)=v(C_j)+1$. For $\ell\ge2$, iterating that identity gives
$$
v(C_{h-\ell-1})+\ell
=v(C_{h-1})+\sum_{i=0}^{\ell-1}v(h-i)
\ge v(C_{h-1})+v(h)+v(h-1).
$$
Another $\ell$ powers of two remain in $2^{2\ell}$. Hence these terms have order at least one greater than $T_1$, whose exact excess over $v(C_{h-1})$ is $1+v(h)+v(h-1)$. The raw term has excess $2h-1$, also strictly greater. This proves the odd-index formula without requiring a closed form for higher coefficients of $H^{2k}$. [Odd-index proof](../../studies/discovery-v/lean/A186997SignedOdd.lean)

At odd degree $N=2h+1$ and even $h$, the penultimate term is again unique at the residual minimum. The cubic coefficient satisfies $3[z^3]H^{2k}=2k(k+2)(2k+5)$, of order one when $k=h-1$ is odd. Differentiation gives $2k\mid(2\ell+1)[z^{2\ell+1}]H^{2k}$. This and subadditivity of the binary digit sum put every $\ell\ge2$ term at least two orders above $T_0$. The penultimate term is exactly one order above $T_0$. [Even half-index proof](../../studies/discovery-v/lean/A186997SignedEven.lean)

## Where the minimum occurs twice

For odd $h\ge5$, let $s(\ell)$ count binary ones. The factorial valuation of the ballot identity gives, for $1\le\ell<h$,
$$
v(T_\ell)-v(T_0)=s(\ell)+\sum_{i=1}^{\ell}v(h^2-i^2).
$$
The formal tail bound uses the equivalent factorial differences and only the factors at $i=1,3$. For $\ell\ge3$ the quantity $h^2-9$ is divisible by eight and $s(\ell)\ge1$. Every one of those terms therefore has excess at least $4+v(h^2-1)$. The raw term satisfies the same strict bound. [Ballot and factorial tail bounds](../../studies/discovery-v/lean/A186997SignedTail.lean)

At $\ell=1,2$ the orders coincide. Using the cubic and quintic Catalan-power coefficients and one adjacent Catalan identity yields the division-free integer equality
$$
15(T_1+T_2)=32 C_{h-3}(h+1)(2h+3)
                (2h^3+5h^2+2h-45).
$$
The cubic is $4\bmod 8$ for every odd $h$. The adjacent Catalan valuation recurrence now shows that the pair has exact excess $3+v(h^2-1)$ over $T_0$. Combining the pair before applying strict dominance proves the last row of the table. At $h=3$, direct extraction from the same source equation gives $a_6=3816$ and $a_6+24=3840$. The general odd-$h\ge5$ rule at that index would have predicted excess six; the actual excess is five. [Paired identity and valuation](../../studies/discovery-v/lean/A186997SignedPair.lean) · [Source boundary coefficients](../../studies/discovery-v/lean/A186997SignedBoundaries.lean) · [Finite-sum assembly](../../studies/discovery-v/lean/A186997SignedAssembly.lean)

The individual coefficient valuations conjectured by Peter Bala concern $v(a_n)$. The preceding research phase gave written proofs of the signed residuals. This phase verifies those residuals, including the tied terms and boundary cases, in Lean 4.33.1. A prior targeted search located the generating-function and parity work of Cameron and Yildiz and Bala’s 2016 OEIS conjectures. Historical priority for the residual formulas remains undetermined. [OEIS revision 51](https://oeis.org/history/view?seq=A186997&v=51) · [Yildiz's binary parity paper](https://arxiv.org/abs/1106.5187)
