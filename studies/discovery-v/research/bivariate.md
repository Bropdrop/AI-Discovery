# A finite polynomial test for a bivariate implicit equation

Work over a commutative ring $R$. Let $F(x,y)=\sum_{i=0}^{D}x^iF_i(y)$ and let $G(y)$ be a polynomial with $G(0)=1$. Suppose $U=xF(x,U)$ and $T=xG(T)$ in $R[[x]]$. Form the single polynomial

$$
N(y)=\sum_{i=0}^{D}y^iF_i(y)G(y)^{D-i}-G(y)^{D+1}.
$$

Then **$U=T$ if and only if $N=0$ as a polynomial**. If the coefficients of $N$ below degree $j$ are zero, $U$ and $T$ agree in degrees zero through $j$, and $[x^{j+1}](U-T)=[y^j]N$. This gives a signed first discrepancy as well as a finite certificate of agreement in all degrees. The comparison works over rings with zero divisors, including all finite residue rings. [Polynomial and finite-row theorems](lean/BivariateRigidity.lean)

## Proof

Set $V=G(T)$. Then $T=xV$ and $V(0)=1$. Substitution into the formula for $N$ gives

$$
N(T)=V^D\big(F(x,T)-G(T)\big).
$$

The polynomial difference $F(x,U)-F(x,T)$ is $(U-T)W$ for some series $W$. Subtraction of the source equations gives

$$
(U-T)V^D(1-xW)=xN(T).
$$

Both factors multiplying $U-T$ have constant term one. Their product has an inverse $B$ with constant term one, so $U-T=xN(T)B$. If $N=y^jQ(y)$, then

$$
U-T=x^{j+1}V^jQ(T)B.
$$

The last three factors have product with constant term $Q(0)$. This proves the coefficient formula. A nonzero polynomial has a first nonzero coefficient, proving necessity in the equality criterion. Sufficiency follows directly from the factorization. [Cleared identity](lean/BivariateEliminant.lean) · [First difference and equality proof](lean/ClearedDiscrepancy.lean)

For example, over $\mathbb Z/4\mathbb Z$ take $G(y)=1+y$ and $F(x,y)=1+2y-x(1+y)$. These give two different polynomial equations. At $D=1$ the eliminant is $G(1+2y)-y(1+y)-G^2=0$, so their formal solutions agree. Adding $2y^2$ to $F$ adds $2y^2G$ to the eliminant, and the solutions first differ by $2$ at degree three.

## Verification

With Lean 4.33.1 on the path, run

```sh
python3 -I verify.py --baseline /path/to/AI-Discovery/studies/governed-discovery \
  --project /path/to/pinned/formal-conjectures
```

The verification script uses the pinned public verifier to compile three project modules in an empty temporary directory. It audits the transitive axioms of every theorem that they own and replays each object with `leanchecker`. The input lock covers the Lean sources, the verifier and the dependency revisions. [Input lock](verification/lean-inputs.json) · [Verification transcript](verification/clean-replay.txt)
