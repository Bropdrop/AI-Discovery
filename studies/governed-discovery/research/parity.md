# A criterion for Mersenne-index parity

Let $A(x)=\sum_{n\ge0} a_n x^n$ be any integer formal power series and let $B$ be its coefficientwise reduction modulo two. The following statements are equivalent.

1. The odd coefficients of $A$ occur exactly at $n=2^k-1$ for $k\ge0$.
2. $B=1+xB^2$ in $\mathbb F_2[[x]]$.
3. There is an integer formal power series $E$ with $A=1+xA^2+2E$.

Indeed, the middle term in the square of a series survives in even degree, and every pair of distinct indices occurs twice in its coefficient. Thus $B(x)^2=B(x^2)$. The fixed-point equation requires constant term one, sets every positive even coefficient to zero and copies the coefficient at $m$ to $2m+1$. Following those steps from zero gives exactly $0,1,3,7,\ldots$. The indicated coefficients also satisfy the recurrence, proving the converse. Coefficientwise divisibility by two of $A-1-xA^2$ gives the last equivalence. [Binary equivalence](../lean/BinaryParity.lean) · [Integral lift](../lean/PrimeFrobenius.lean) · [The original three equations](../sources/family.md)

For any $d\ge2$, the substitution equation $B(x)=1+xB(x^d)$ has its unique normalized solution $\sum_{k\ge0}x^{R_k}$, where $R_k=(d^k-1)/(d-1)$. Coefficient comparison proves this over any nonzero commutative ring with identity. In particular the residue at each surviving position is one. Over $\mathbb F_p$ the Frobenius identity applies to $d=p^r$ for every $r\ge1$. For odd $p$, specifying only which coefficients are nonzero leaves room for values other than one, so a converse for arbitrary integer series must specify the actual residues. [Coefficient classification](../lean/PointedCoefficients.lean) · [Prime-power Frobenius](../lean/FrobeniusOverRing.lean) · [Classification for composite moduli](composite.md)

Parity by itself determines no higher valuation of a general lift. At an index outside the support one may independently choose coefficient $2$, $4$ or any other even integer, and the resulting series still satisfies the equivalent conditions above. Stronger conclusions need extra information about the original equation. For a fixed correction $E$, repeated substitution recovers successively more digits. In A186997 its particular algebraic equation yields an exact valuation at every positive index. [Precision of substitution](lifts.md) · [Exact A186997 valuations](a186997.md)
