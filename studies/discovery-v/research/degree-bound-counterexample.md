# A degree-twelve multiplier with positive ternary repunit support

Over $R=\mathbb Z/12\mathbb Z$, take $P(Y)=1+8Y^3+6Y^{12}$. The unique solution of $S=xP(S)$ has nonzero coefficients exactly at $1,4,13,40,\ldots$, the positive ternary repunits. The polynomial has degree twelve, and its coefficient $6$ in degree twelve rules out equality with any $1+tY^3$. Thus the cubic-binomial classification for bounded multipliers cannot extend to all polynomial degrees. [Lean theorem](../lean/BeyondDegreeBound.lean)

Modulo three the equation is $S=x(1+2S^3)$. The weighted repunit criterion gives nonzero coefficients exactly at the positive ternary repunits. Modulo four the equation becomes $S=x(1+2S^{12})$. Take $T=x+2x^{13}$. The difference $T^{12}-x^{12}$ is divisible by $T-x=2x^{13}$, so $2(T^{12}-x^{12})=0$ modulo four. Hence $x(1+2T^{12})=T$; uniqueness identifies the reduction with $T$. Its support consists of degrees 1 and 13. Both are already positive ternary repunits.

An element modulo twelve vanishes exactly when it vanishes modulo three and modulo four. Applying that fact coefficientwise gives the union of the two supports and proves the stated all-index claim. This counterexample gives no lower bound on the first degree where the bounded classification can fail.

The Lean declarations `driver_degree`, `source_support` and `beyond_degree_counterexample` verify the exact degree, support, and combined conclusion respectively. [Individual kernel replay](kernel-replay.txt) · [Source dependency hashes](closure-inputs.json) · [Fresh dependency-closure replay](closure-replay.txt)
