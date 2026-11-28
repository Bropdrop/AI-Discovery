# An unbounded subset of prime-power repunits forces a binomial driver

Let $p$ be prime and $d=p^r>1$. Define $N_0=0$ and $N_{k+1}=1+dN_k$, so the positive base-$d$ repunits are $N_1=1,N_2=1+d,\ldots$. Let $P\in\mathbf F_p[Y]$ be any polynomial, of arbitrary degree, and let $S\in\mathbf F_p[[x]]$ satisfy $S=xP(S)$. This equation determines each coefficient from earlier ones.

**Theorem.** The support of $S$ is an unbounded subset of $\{N_k:k\ge1\}$ if and only if
$$
P(Y)=c+aY^d\qquad(c,a\in\mathbf F_p^\times).
$$
In this case every positive repunit is occupied, and $[x^{N_{k+1}}]S=ca^k$ for every $k\ge0$. The degree $d$ follows from the support assumption. [Formal iff and coefficient formula](../lean/PrimeRepunitRigidity.lean) · [Degree theorem](../lean/RepunitDegreeDescent.lean)

For example, take $p=3$, $d=9$, $c=a=2$. The only nonzero terms start $2x+x^{10}+2x^{91}+x^{820}$. Over $\mathbf F_2$ both nonzero parameters are one, so the possible coefficient pattern is unique for each $d=2^r$.

## Coefficient extraction on a lacunary series

Write $E_dF=F(x^d)$. If $U$ has support in the positive repunits, there is a unique series $U'$ of constant zero satisfying
$$
U=x\bigl(b+E_d U'\bigr),\qquad b=[x]U .
$$
Indeed $[x^n]U'=[x^{dn+1}]U$ for $n>0$. The index rule $N_{k+1}=1+dN_k$ shows that $U'$ also has support in positive repunits and inherits unboundedness. This step permits as many missing coefficients as the original hypothesis does. [Tail identities](../lean/SparseRepunitTail.lean)

For $U=S$, its first coefficient $c=P(0)$ is nonzero. Otherwise the zero series would solve $S=xP(S)$, and uniqueness would contradict unbounded support. Consequently $S=xV(x^d)$ with $V(0)=c\ne0$.

Suppose a polynomial $H$ satisfies $H(S)=E_d W$. Then all coefficients of $H$ at exponents outside $d\mathbb N$ vanish. If $j$ were the least exponent outside $d\mathbb N$ with $H_j\ne0$, each lower surviving term $S^i=x^i V(x^d)^i$ would have $d\mid i$, so it could not contribute at $x^j$. Higher terms start above $j$. Thus $[x^j]H(S)=H_jc^j\ne0$, contradicting $H(S)=E_dW$. It follows that $H(Y)=B(Y^d)$ for a polynomial $B$. [Polynomial substitution lemma](../lean/LacunaryComposition.lean)

## The degree descent

Start with $K_0(Y)=Y$, so $K_0(S)=S$. Assume $K_i(0)=0$ and that $U_i=K_i(S)$ has unbounded support in the positive repunits. Define the polynomial
$$
 H_i(Y)=P(Y)\frac{K_i(Y)}{Y}.
$$
Since $S=xP(S)$, we have $U_i=xH_i(S)$. Put $b_i=[x]U_i$ and let $U_{i+1}$ be its extracted tail. Cancelling $x$ in the two expressions for $U_i$ gives $H_i(S)=E_d(b_i+U_{i+1})$. The substitution lemma gives $H_i(Y)=B_i(Y^d)$.

Over the prime field, raising to $d=p^r$ fixes each coefficient and multiplies each exponent by $d$. Hence $S^d=E_dS$ and
$$
 E_d(B_i(S))=B_i(S^d)=H_i(S)=E_d(b_i+U_{i+1}).
$$
The substitution $E_d$ is injective, so $K_{i+1}=B_i-b_i$ satisfies $K_{i+1}(S)=U_{i+1}$. Both $S$ and $U_{i+1}$ have constant zero. Therefore $K_{i+1}(0)=0$. The new tail still has unbounded support, which ensures $K_{i+1}$ is nonconstant. This constructs the sequence indefinitely.

Set $e_i=\deg K_i$ and $M=\deg P$. Each $e_i\ge1$, and the polynomial identity above gives
$$
d e_{i+1}+1=M+e_i .
$$
Subtracting successive equations shows that the integer $e_1-e_0$ is divisible by $d^n$ for every $n$. Therefore $e_1=e_0=1$, giving $M=d$. Applying the substitution lemma to $K_0$ also shows that $P$ has coefficients only at multiples of $d$. Its constant and degree-$d$ coefficients are nonzero, forcing $P=c+aY^d$.

Conversely, this binomial gives $S=cx+axS(x^d)$. Comparing coefficients yields $[x]S=c$ and $[x^{N_{k+1}}]S=a[x^{N_k}]S$ for $k\ge1$. All other coefficients vanish by induction on the index. This gives the stated formula at every repunit.

## Verification

All four modules were compiled under Lean 4.33.1 with warnings treated as errors and checked with Lean's separate kernel replay program. The two additional standard Mathlib modules used for polynomial contraction and the prime-field instance were built from their unchanged sources at revision `0df444a360eaa60ab8c11dca51a86af692955474`. [Compiler and kernel transcript](../verification/descent-replay.txt)
