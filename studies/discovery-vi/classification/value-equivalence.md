# Which polynomial drivers give the same series?

Let $R$ be a commutative ring. Each polynomial $P\in R[Y]$ has a unique formal solution $S_P=xP(S_P)$. Define its **signature** as the polynomial $I_P(Y)=P(P(0)Y)$. Then $S_P=S_Q$ exactly when $I_P=I_Q$. If the signatures first differ at degree $j$, the first unequal solution coefficients are in degree $j+1$, and their signed difference is

$$
[x^{j+1}](S_P-S_Q)=P(0)^jP_j-Q(0)^jQ_j.
$$

Thus it suffices to check the input coefficients through $\max(\deg P,\deg Q)$. This includes zero divisors and nilpotent slopes. If the constants differ, the test reports their difference in degree one. If they coincide at $c$, the test in degree $j$ compares $c^jP_j$ and $c^jQ_j$. The driver coefficients themselves can differ at an earlier degree that this multiplication annihilates. [Ring theorem and finite comparison](../lean/DriverValueRigidity.lean) · [First-witness search](../lean/DriverValueCertificate.lean)

## Why the first difference survives

Write $c=Q(0)$. The slope factorization for the reference source writes $S_Q=cV$ with $V=xL$ and $L(0)=1$. To see this, write $Q(Y)=c+YD(Y)$, define $M(Y)=1+YD(cY)$, let $V=xM(V)$, and put $L=M(V)$. Then $cV=xQ(cV)$, so uniqueness gives $S_Q=cV$. No inverse of $c$ is needed.

Set $H(Y)=(P-Q)(cY)$. Polynomial evaluation gives $P(S_P)-P(S_Q)=(S_P-S_Q)W$ for some series $W$. Subtracting the implicit equations yields

$$
(S_P-S_Q)(1-xW)=xH(V).
$$

The factor $1-xW$ has an inverse with constant term one. If $H$ vanishes below degree $j$, write $H=Y^jA$. The right side becomes $x^{j+1}L^jA(V)$. Its degree-$j+1$ coefficient is $A(0)=c^j(P_j-Q_j)$, and multiplication by the inverse preserves this coefficient. For $j>0$ agreement of the signatures through their constants gives $P(0)=Q(0)$. This proves the symmetric formula. Applying the first-difference identity at every index proves the equivalence for infinite series.

## Canonical representatives modulo a positive integer

For $R=\mathbb Z/m\mathbb Z$, use least nonnegative lifts, write $c=P_0$, and set

$$
q_j=\frac m{\gcd(m,c^j)}.
$$

With the slope held fixed, $c^jP_j=c^jQ_j\pmod m$ is equivalent to $P_j=Q_j\pmod{q_j}$. The canonical driver chooses the coefficient $P_j\bmod q_j$ in $[0,q_j)$. This preserves the slope because $q_0=m$. It does not increase degree. Every solution has precisely one such representative; normalizing twice gives the same polynomial. A unit slope preserves the whole driver, while a zero slope sends every driver to the zero representative. [Canonical representatives](../lean/CanonicalDriver.lean) · [Uniqueness by solution class](../lean/DriverValueCertificate.lean)

For example, modulo 12 at slope 2 the coefficient moduli start $12,6,3,3,3,\ldots$. The drivers $2+Y+Y^2$ and $2+7Y+4Y^2$ generate the same infinite series. Comparing the first of these to $2+7Y+5Y^2$, the linear difference vanishes after multiplication by 2. The quadratic signature difference is $4(1-5)=8\pmod {12}$, so the degree-three coefficients are the first to differ, by 8 in that order.

## Verification and scope

Lean 4.33.1 proves the ring statement for every commutative ring and the canonical result for every positive modulus. The separate Python grid recomputes seven solution coefficients from the defining equation using Horner evaluation and direct convolutions. It tests every polynomial of degree at most three modulo each integer from one through eight and also checks signed first discrepancies. [Grid implementation](../dossiers/values/check_values.py) · [Grid results](../dossiers/values/verification/canonical-grid.txt) · [Clean kernel replay](../dossiers/values/verification/clean-replay.txt)

The degree bound in the finite test is the maximum degree of the two actual inputs. There is no uniform cutoff across unrestricted polynomial degrees. These identities follow from formal polynomial division by $Y$ and the filtration by powers of $x$; no claim of historical priority is required.
