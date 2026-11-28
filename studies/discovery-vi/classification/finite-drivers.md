# When does a polynomial driver generate finitely many nonzero coefficients?

Let $m\ge1$, $P(Y)=\sum_{i=0}^d b_iY^i$ over $\mathbb Z/m$, and $S(x)=xP(S(x))$. The factor $x$ determines coefficients successively, so the formal solution exists and is unique for every driver. Choose any nonnegative representative $c$ of $b_0$ and put $q=m/\gcd(m,c)$.

**Finite-support decision.** The support of $S$ is finite if and only if, for every prime $p\mid q$ and $1\le i\le d$,
$$
                  b_i c^{i-1}=0\pmod p.
$$
The executable Boolean in the fourth Lean module accepts the modulus, the constant coefficient, and the list of higher coefficient representatives. Its reflection theorem identifies its return value with finite support of the actual series and allows trailing zeros and noncanonical representatives. [Executable decision](../lean/FiniteDriverDecision.lean)

Coefficients on the left can be replaced by any integer representatives. When $q=1$ the solution is zero. When $c$ is a unit, the test simply asks whether the driver reduces to a constant polynomial modulo every prime divisor of $m$. For $m=p^a$ in a finite case with unit slope, $a$ polynomial iterations beginning from zero recover the exact answer. [All-slopes finite decision](../lean/FiniteDriverAllSlopes.lean) · [Unit-slope and prime-power theorems](../lean/FiniteDriverModular.lean)

## Why the prime test decides both sides

First work with a unit $c$. Suppose $S$ is a polynomial and reduce its defining identity modulo a prime $p\mid m$. Write $Q$ for its reduced polynomial. The identity $Q=x\bar P(Q)$ implies $\bar P(Q)\ne0$, for otherwise $Q=0$ and $\bar P(0)=\bar c\ne0$. Degrees over the field thus give $\deg Q=1+(\deg\bar P)\deg Q$, forcing $\deg\bar P=0$.

Conversely, let $t=\prod_{p\mid m}p$. If every nonconstant coefficient is divisible by each of these primes, write $P=c+tH$ in $(\mathbb Z/m)[Y]$. For $F(T)=xP(T)$, the divisibility $U-V\mid H(U)-H(V)$ shows that $t^n$ divides $S-F^n(0)$ for every $n$. Since $t^m=0$ in the residue ring, $S=F^m(0)$ is a polynomial. If $m=p^a$, one may use $t=p$, so that $a$ steps suffice. [Common-factor and domain proof](../lean/FiniteDriverCore.lean)

For arbitrary $c$, set
$$
 B(Y)=1+\sum_{i=1}^d b_i c^{i-1}Y^i,\qquad T=x B(T).
$$
Then $S=cT$ by substituting the equation and invoking uniqueness. For each coefficient $t_n$ of $T$, $ct_n=0\pmod m$ exactly when $t_n=0\pmod q$. Reducing $T$ modulo $q$ leaves the same support as $S$ and gives a source equation with unit slope $B(0)=1$. The unit case applied over $\mathbb Z/q$ proves the stated decision. This argument works when $q=1$ as well. The Lean formalization quantifies over the actual source series and identifies polynomiality with eventual vanishing of its coefficients.

## A linear degree bound and an explicit finite result

When the test passes and $q>1$, put $e=\max_{p\mid q}v_p(q)$. Then the finite polynomial has degree at most $1+d(e-1)$ and $F^e(0)=S$. These are written consequences for the all-slopes case. To see the iteration statement, reduce the normalized iteration $T\mapsto xB(T)$ modulo $q$. The common scalar $t=\prod_{p\mid q}p$ satisfies $t^e=0$ there. Each original iteration on $cT$ equals $c$ times the corresponding normalized iteration, so equality of normalized coefficients modulo $q$ gives equality of scaled coefficients modulo $m$.

For the sharper degree bound, expand $T=xB(T)$ as a sum of rooted ordered trees, weighting a vertex with $i$ children by $[Y^i]B$. This expansion follows directly by cutting a tree at the root. In any nonzero contribution modulo $q$, there are at most $e-1$ vertices with at least one child: each contributes a multiple of $t$. If the tree has $n$ vertices, its $n-1$ edges are the sum of outdegrees, hence $n-1\le d(e-1)$. Scaling by $c$ proves the assertion for $S$. Equality is attainable. For $m=p^a$ and $P=1+pY$, the solution is $x+px^2+\cdots+p^{a-1}x^a$. [Classical formal implicit equations and their rooted-tree expansions, Sokal](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf)

## Examples and checks

* In $\mathbb Z/8$, the driver $2+2Y+Y^2$ has the polynomial solution $2x+4x^2+4x^3$. Its quadratic coefficient is a unit modulo 2. The effective modulus is $q=4$ and the coefficient in the normalized driver is $2$.
* Still in $\mathbb Z/8$, $P=2+Y$ gives $S=2x/(1-x)$ with infinitely many nonzero coefficients; both source equations have zero reduction modulo 2.
* In $\mathbb Z/6$ the unit-slope driver $1+2Y$ is constant modulo 2 and has a nonconstant reduction modulo 3. Its support is infinite.
* The independent test covers all 11,025 polynomials of degree at most two over the rings $\mathbb Z/m$ for $1\le m\le14$. In the 1,685 finite cases it checks exact equality $F(S)=S$ as polynomials. In every tested infinite case the candidate $F^e(0)$ fails that exact equality. The universal classification follows from the proof. [Test program](../dossiers/finiteness/tests/check_finite.py) · [Transcript](../dossiers/finiteness/verification/independent-tests.txt)

## General ring context and attribution

The same unit-slope argument works over any commutative ring $R$. The solution is a polynomial exactly when every nonconstant driver coefficient is nilpotent. For necessity, reduce modulo each prime ideal and use the domain degree argument. The intersection of prime ideals is the nilradical. For sufficiency, the finite set of nilpotent coefficients generates a nilpotent ideal $J$: if coefficient $b_i$ satisfies $b_i^{e_i}=0$, any product of more than $\sum_{i=1}^d(e_i-1)$ such coefficients vanishes. Each additional Picard step gains a factor of $J$, or the same tree proof bounds the degree. This general-ring characterization and the linear degree bound are written results. The local Lean modules verify the full residue-ring decision, the general domain obstruction and the common-scalar Picard argument.

Gilmer’s 1968 classification of one-variable polynomial automorphisms over a commutative ring uses unit linear coefficients and nilpotent higher coefficients. It is closely related to the unit-slope case through the compositional inverse $Y/P(Y)$. Sokal treats formal implicit equations and their tree expansions over rings. These classical results supply context for the criterion. Historical priority for the explicit all-slopes residue test has not been established. [Gilmer, *R-Automorphisms of R[X]*](https://doi.org/10.1112/plms/s3-18.2.328) · [Sokal, *A ridiculously simple and explicit implicit function theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf)
