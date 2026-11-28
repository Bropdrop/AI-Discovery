# Recovering a polynomial from its implicit power series

Let $R$ be a commutative ring. For $P,Q\in R[Y]$ let $S,T\in R[[x]]$ solve $S=xP(S)$ and $T=xQ(T)$. If $P$ and $Q$ agree through degree $j-1$, then $S$ and $T$ agree through degree $j$ and

$$
[x^{j+1}](S-T)=Q(0)^j[Y^j](P-Q).
$$

When $Q(0)=1$, the first discrepancy in the multipliers appears one degree later in the solutions and has exactly the same value. When multiplication by $Q(0)$ is injective, every finite prefix of the solution determines the corresponding prefix of the multiplier. In particular, $S=T$ if and only if $P=Q$. The results concern formal polynomials, including over finite rings where different formal polynomials can induce the same function on the ring. [PolynomialRigidity.lean](lean/PolynomialRigidity.lean)

## Proof

Write $P(Y)-Q(Y)=Y^j B(Y)$. The polynomial identity that $s-t$ divides $P(s)-P(t)$ gives some $W\in R[[x]]$ with $P(S)-P(T)=(S-T)W$. Set $D=S-T$ and $V=Q(T)$. Since $T=xV$, subtraction gives

$$
D=x^{j+1}V^jB(T)+xDW.
$$

Successively comparing coefficients shows that $x^{j+1}$ divides $D$. The term $xDW$ then vanishes through degree $j+1$. The coefficient in that degree of the first term is $V(0)^jB(0)=Q(0)^j[Y^j](P-Q)$. This argument handles $j=0$ and nilpotent coefficients without division.

When $Q(0)$ acts injectively, so do all its powers. The coefficient identity now successively recovers each multiplier coefficient. This hypothesis is sharp as a uniform criterion on the constant $c=Q(0)$. If $ca=0$ for some nonzero $a$, the distinct multipliers $c$ and $c+aY$ both produce $S=xc$. This also shows why a nonzero constant alone can fail in a ring with zero divisors. [Sharp criterion](lean/PolynomialRigidity.lean)

Existence holds over the same arbitrary ring. Starting from zero, iterate the map $U\mapsto xP(U)$. Divisibility of $U-V$ by $x^k$ implies divisibility of the difference of the next iterates by $x^{k+1}$. The degree-$i$ coefficient therefore stabilizes by iteration $i+1$. Those stable coefficients form a solution, and the first-discrepancy theorem gives uniqueness. [PointedPolynomialExistence.lean](lean/PointedPolynomialExistence.lean)

## Equations with constant term one

For $A=1+xP(A)$ and $B=1+xQ(B)$, substitute $S=A-1$ and $T=B-1$. The multipliers become $P(1+Y)$ and $Q(1+Y)$. Thus the normalization for the unshifted polynomials is $Q(1)=1$. Comparing their translated polynomial coefficients gives the location and signed value of the first discrepancy in $A$ and $B$. Substitution $Y\mapsto Y-1$ recovers the original polynomials. This argument proves a coefficient statement at every precision.

For prime $p$ and $d=p^r$, the coefficient values of the solution $A=1+xA^d$ over a ring of characteristic $p$ are one at $0,1,1+d,1+d+d^2,\ldots$ and zero elsewhere. The historical Frobenius classification and polynomial rigidity together show that a solution of $A=1+xP(A)$ has these precise coefficient values if and only if $P(Y)=Y^d$. For integer $P$, the same characterization holds modulo $p$ exactly when the reduced polynomial equals $Y^d$ in $\mathbb F_p[Y]$. [RepunitPolynomialRigidity.lean](lean/RepunitPolynomialRigidity.lean)

## Support and a degree bound

When $P(0)=1$ and $\deg P\le d$, the absence of terms in degrees $2$ through $d$ of $S=xP(S)$ is equivalent to $P(Y)=1+cY^d$ for $c=[Y^d]P$. Indeed $x$ is the solution for the multiplier $1$. Its coefficients in degrees zero and one agree automatically with those of $S$. Agreement through degree $d$ now forces equality of multiplier coefficients below $d$. The degree bound exhausts the remaining possibilities. This works over arbitrary commutative rings and for $d>1$. Without a degree bound the same finite comparison constrains the prefix alone. [BoundedMultiplierGap.lean](lean/BoundedMultiplierGap.lean)

Complete support determines every coefficient over $\mathbb F_2$. Over each $\mathbb Z/m\mathbb Z$ for $m\ge3$, the normalized equations $G=x(1+G)$ and $H=x(1-H)$ have different solutions and the same support in every positive degree. Even in characteristic two, a product ring can have this behavior. [Examples and their proofs](examples/README.md)

## Reproduction and provenance

The arithmetic is formalized as Mathlib `Polynomial` and `PowerSeries` declarations in Lean 4.33.1. The compiler and dependency pins are checked by the verifier from the public baseline. The run stages the six new modules and their four historical Lean dependencies, recompiles them in an empty temporary object directory, audits the transitive axioms of all project theorems and runs `leanchecker` on each object. From this directory, run

```sh
python3 -I verify.py --baseline /path/to/AI-Discovery/studies/governed-discovery \
  --project /path/to/pinned/formal-conjectures
```

The baseline directory supplies the checksummed verifier and Frobenius modules. The project directory supplies the external packages at their pinned revisions and their compiled imports. [Input hashes](verification/lean-inputs.json) · [Clean build and replay](verification/clean-replay.txt)

Formal implicit equations and Lagrange inversion are classical. The displayed triangular identity follows from polynomial factorization and the degree filtration. This package supplies a checked general-ring formulation and applications. [Gessel, *Lagrange inversion*](https://doi.org/10.1016/j.jcta.2016.06.018)
