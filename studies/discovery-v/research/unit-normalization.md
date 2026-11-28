# Polynomial equations with an arbitrary unit constant

Let $R$ be a commutative semiring, $c\in R^\times$, and suppose $S=c+xP(S)$ for $P\in R[Y]$. Set $T=c^{-1}S$ and $Q(Y)=c^{-1}P(cY)$. Direct substitution gives the equivalence

$$
 S=c+xP(S)\quad\Longleftrightarrow\quad T=1+xQ(T).
$$

The change preserves coefficient support and polynomial degree. Its inverse uses the unit $c^{-1}$. For $d\ge1$, $[Y^d]Q=c^{d-1}[Y^d]P$, while $Q(0)=c^{-1}P(0)$. Thus a classification for degree-bounded drivers at constant one transfers to any unit constant by replacing the driver with $Q$ and its highest-degree weight with $c^{d-1}[Y^d]P$. The coefficientwise proof uses only that multiplication by a unit is bijective. [Normalization and coefficient formulas](../lean/UnitConstantNormalization.lean)

## Two zero-divisor constants

Over $\mathbb Z/6\mathbb Z$, take $c=3$. The distinct quadratic drivers $P(Y)=Y^2$ and $H(Y)=Y^2+2Y$ give the same series

$$
S=3+3x+3x^3+3x^7+3x^{15}+\cdots.
$$

To see this, let $A=1+xA^2$ be the natural-coefficient Catalan series and reduce $3A$ modulo six. Since $3^2=3$ and $2\cdot3=0$, both driver equations hold. Each coefficient of $3A$ is three precisely where the Catalan coefficient is odd, namely the binary repunit indices $2^k-1$, and zero elsewhere. This example retains the full infinite support while an entire linear term of the driver becomes invisible. The general coefficientwise recursion determines a solution uniquely because the driver is multiplied by $x$. [Checked infinite example](../lean/ZeroDivisorDrivers.lean)

Over $\mathbb Z/4\mathbb Z$, take $c=2$ and $P(Y)=Y^2$. Since $2^2=0$, $S=2$ satisfies $S=2+xS^2$. Every positive-degree coefficient vanishes. The same series solves the equation with zero driver. Together these examples exhibit distinct behaviors of zero-divisor constants. [Checked constant example](../lean/ZeroDivisorDrivers.lean) · [Verification transcript](../verification/normalization-audit.txt)
