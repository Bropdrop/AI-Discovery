# A degree-twelve multiplier with positive ternary repunit support

Over $R=\mathbb Z/12\mathbb Z$, take $P(Y)=1+8Y^3+6Y^{12}$. The unique solution of $S=xP(S)$ has nonzero coefficients exactly at $1,4,13,40,\ldots$, the positive ternary repunits. The polynomial has degree twelve, and its coefficient $6$ in degree twelve rules out equality with any $1+tY^3$. Thus the cubic-binomial classification for bounded multipliers cannot extend to all polynomial degrees. [Lean theorem](../lean/BeyondDegreeBound.lean)

Modulo three the equation is $S=x(1+2S^3)$. The weighted repunit criterion gives nonzero coefficients exactly at the positive ternary repunits. Modulo four the equation becomes $S=x(1+2S^{12})$. Take $T=x+2x^{13}$. The difference $T^{12}-x^{12}$ is divisible by $T-x=2x^{13}$, so $2(T^{12}-x^{12})=0$ modulo four. Hence $x(1+2T^{12})=T$; uniqueness identifies the reduction with $T$. Its support consists of degrees 1 and 13. Both are already positive ternary repunits.

An element modulo twelve vanishes exactly when it vanishes modulo three and modulo four. Applying that fact coefficientwise gives the union of the two supports and proves the stated all-index claim. 

The Lean declarations `driver_degree`, `source_support` and `beyond_degree_counterexample` verify the exact degree, support, and combined conclusion respectively. [Individual kernel replay](../verification/degree-bound-kernel.txt) · [Source dependency hashes](../verification/degree-bound-inputs.json) · [Fresh dependency-closure replay](../verification/degree-bound-closure.txt)


## Unbounded degrees

The same construction works for every exponent $e>3$ for which $e+1$ is a ternary repunit. For $P_e(Y)=1+8Y^3+6Y^e$, the reduction modulo three is unchanged. Modulo four the source is $x+2x^{e+1}$ because the difference between its $e$-th power and $x^e$ is a multiple of two. The extra degree $e+1$ already belongs to the ternary support. The coefficient of $Y^e$ is six, so $P_e$ has exact degree $e$ and differs from every cubic-binomial multiplier.

In particular, for every bound $N$ there is such a driver of degree strictly greater than $N$ with a unique solution and precisely the same support in every degree. The Lean theorem `unbounded_nonbinomial_drivers` quantifies the bound, driver, solution and all indices explicitly. The first possible degree of a counterexample remains a separate question. [Infinite family](../lean/BeyondDegreeFamily.lean) · [Independent kernel replay](../verification/family-kernel-replay.txt)
