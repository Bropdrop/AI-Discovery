# The 2-adic error after a dyadic number of Catalan terms in A186997

Write $A(x)=\sum_{n\ge0}a_nx^n$ for the unique integral series satisfying $A=1+xA^3+x^2A^4$, and $C(z)=1+zC(z)^2$ for the Catalan series, $C(z)=\sum C_jz^j$. Paul D. Hanna recorded the sequence A186997. Its truth-table interpretation and generating function were studied by Peter J. Cameron and Volkan Yildiz. Peter Bala’s 2016 OEIS conjectures specify the 2-adic orders of the individual $a_n$. Here we determine the order of the error after retaining any dyadic number of terms in a Catalan expansion of $a_n$. [OEIS A186997](https://oeis.org/A186997) · [Historical OEIS revision](https://oeis.org/history/view?seq=A186997&v=51) · [Cameron and Yildiz](https://arxiv.org/abs/1106.4443)

## Exact truncation theorem

Let $N=2h+r$, $r\in\{0,1\}$. For $0\le i<h$ put $k=h-i$, $j=2i+r$ and define the positive integer
$$
 T_i=C_{k-1}\,2^j[z^j]C(z)^{2k}.
$$
Write $s$ for binary digit sum and $v$ for 2-adic valuation on nonzero integers. For every $L=2^e$ with $e\ge1$ and $L<h$, define $E_L=a_{N-1}+\sum_{i=0}^{L-1}T_i$. Then $E_L\ne0$, and
$$
\boxed{\quad v(E_L)=s(h-L-1)+2L+r+s(2L+r)+s(2h+r)-s(h+L+r-1)-1.\quad}
$$
In particular $a_{N-1}\equiv-\sum_{i<L}T_i+2^{v(E_L)}\pmod {2^{v(E_L)+1}}$. At $h=3,r=0,L=2$ this reads $614+2+56=672=2^5\cdot21$. The theorem covers both parities and arbitrarily deep truncations. Its source and the existence and uniqueness of $A$ are verified in Lean 4.33.1. [Formal theorem](../lean/A186997DyadicResolution.lean)

## Proof

Set $u=xC(2x)$. The Catalan decomposition is $xA=u-u^2C(u^2)$. One way to check it is to put $w=u^2C(u^2)$, use $u=x+2u^2$ and $w=u^2+w^2$, and eliminate $u$ in favor of $f=u-w$. This gives $f^4+f^3-xf+x^2=0$. Since $f=x+O(x^2)$, $f/x$ satisfies the defining equation. Recursion on degree gives uniqueness. Taking coefficients produces $a_{N-1}=U_N-\sum_{i=0}^{h-1}T_i$, $U_N=[x^N]u$. Crucially, $U_N=2T_{h-1}$ for $N\ge2$, by $u=x+2u^2$ and $C_0=1$.

The ballot identity $(2j+2k)[z^j]C(z)^{2k}=2k\binom{2j+2k}{j}$ shows that every $T_i$ is positive. The identity follows from Lagrange inversion or, in the Lean source, from the Catalan recurrence and Pascal’s identity. Let $V_i=v(T_i)$. The facts $v(C_{k-1})=s(k)-1$, $s(m-1)=s(m)+v(m)-1$ for $m>0$, and the binary carry formula for a binomial coefficient give
$$
 V_i+s(h+i+r-1)+1=s(h-i-1)+(2i+r)+s(2i+r)+s(2h+r).
 \tag{1}
$$
Indeed, $v([z^j]C^{2k})=v(k)-v(k+j)+s(j)+s(2k+j)-s(k+j)$. Substitution gives (1) immediately. [Digit identity in Lean](../lean/A186997TailOrders.lean) · [Gessel on Lagrange inversion](https://doi.org/10.1016/j.jcta.2016.06.018)

Applying the identity for $s(m-1)$ to the difference of (1) at $i$ and $i+1$ yields
$$
 V_{i+1}-s(i+1)=V_i-s(i)+v(h-i-1)+v(h+i+r)
 \qquad (i+1<h).
 \tag{2}
$$
Hence $V_i-s(i)$ is nondecreasing. Across any two increments it rises strictly, since one of the two consecutive positive integers $h-i-1$ and $h-i-2$ is even. For $L=2^e$ with $e\ge1$ we have $s(L)=1$, $s(L+1)=2$. It follows from (2) that $V_{L+1}>V_L$ whenever the next term exists. At every $i\ge L+2$ the adjusted quantity has risen strictly and $s(i)\ge1=s(L)$, giving $V_i>V_L$ as well. This proves strict separation throughout the remaining tail. [Dyadic separation in Lean](../lean/A186997DyadicPivot.lean)

Finally $U_N=2T_{h-1}$ is divisible by $2^{V_L+1}$, including at the endpoint $h=L+1$. All terms after $T_L$ enjoy the same divisibility. Consequently $E_L=U_N-\sum_{i=L}^{h-1}T_i\equiv -T_L\equiv 2^{V_L}\pmod{2^{V_L+1}}$. This proves nonvanishing, the exact order $V_L$, and the formula by (1).

## All-prime term ratios and limits of the assertion

The factorial expression
$$
T_i=\frac{2^{j+1}(2k-2)!(2k+2j-1)!}{((k-1)!)^2 j!N!}
$$
gives the following equality for every neighboring pair ($k\ge2$).
$$
\frac{T_{i+1}}{T_i}=
\frac{4(k-1)(k+j)(2k+2j+1)}{(2k-3)(j+1)(j+2)}.
\tag{3}
$$
Thus the difference of term valuations at an arbitrary prime $p$ is the sum of the valuations of the numerator factors minus the corresponding denominator sum. For $p=2$ this is $1+v(h-i-1)+v(h+i+r)-v(i+1)$, equivalent to (2). The written factorial derivation of (3) also explains why the same dominance should be tested separately at each odd prime.

| $p$ | $h$ | $r$ | $L$ | $v_p(T_L)$ | $v_p(E_L)$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 3 | 1 | 1 | 7 | 8 |
| 2 | 5 | 1 | 3 | 12 | 11 |
| 2 | 18 | 1 | 14 | 36 | 38 |
| 3 | 4 | 1 | 2 | 0 | 2 |
| 5 | 4 | 0 | 2 | 1 | 0 |

The first row excludes $e=0$ from the universal dyadic theorem. The next two rows rule out arbitrary cutoffs and even cutoffs as replacements. Both larger and smaller residual orders occur. The last rows rule out the direct substitution of 3 or 5 for the prime in the theorem. The exact adjacent relation still holds in each case. [Independent tests](../dossiers/valuations/tests/check_dyadic.py) · [Results](../dossiers/valuations/verification/independent-tests.txt)

### The deficit at even cutoffs is unbounded

For any integer $q\ge5$ take $h=2^q+2$, $L=2^q-2$, $r=1$. Exactly four terms remain. In the form $V_{i+1}-V_i=1+v(h-i-1)+v(h+i+1)-v(i+1)$, equation (2) gives successive increments $1,3-q,1$. Indeed, the factors $h-i-1$ are $3,2,1$, the middle factor $h+i+1$ has orders $0,1,0$, and $i+1$ has orders $0,q,0$. The four orders are therefore $V_L,V_L+1,V_L+4-q,V_L+5-q$. The third is uniquely minimal and $U_N=2T_{L+3}$. It follows that $v(E_L)=V_L+4-q$. Even cutoffs can thus overestimate the residual precision by arbitrarily many binary digits when one uses only the first omitted term. This family follows as a written corollary of the verified adjacent identity and endpoint equality.

## Historical scope

A targeted literature search on 2026-11-28 combined A186997, false entries in truth tables, dyadic truncation, 2-adic correction, and Catalan digit sums. It located the earlier generating-function, parity and coefficient-valuation results. The sources consulted did not identify the dyadic truncation theorem above. The argument uses classical ballot and binomial arithmetic. Priority for the residual formulas remains undetermined. [Truth-table generating functions](https://arxiv.org/abs/1106.4443) · [Yildiz on parity](https://arxiv.org/abs/1106.5187) · [OEIS conjectures and source credits](https://oeis.org/A186997)
