# The optimal modulus for the first correction to reflected Catalan coefficients

Let $A=E+O$, where $E$ and $O$ are its even and odd parts. For an integer $b$, define $A$ by
\[
 A=1+x(E^2+bEO+O^2).
\]
The coefficient of $x^{n+1}$ depends only on coefficients through degree $n$, so this equation defines a unique integral series. Write $a_n=[x^n]A$ and $C_n=\binom{2n}{n}/(n+1)$.

For every positive integer modulus $m$, the following two formulas hold for all $n\ge1$ **if and only if $m\mid b^2$**.
\[
 a_{2n}\equiv b C_{n-1}\pmod m,\qquad
 a_{2n+1}\equiv C_n+b\binom{2n}{n}\pmod m .
\]
The remaining coefficients are $a_0=a_1=1$. For $b=0$ the formulas are integer identities. The formal theorem also handles arbitrary ring homomorphisms out of $\mathbb Z$. In a commutative coefficient ring the necessary and sufficient condition is exactly that the image of $b$ have square zero.

| Hanna sequence | Parameter $b$ | Optimal positive modulus | Check at degrees four and five |
|---|---:|---:|---|
| A368633 | 6 | 36 | $114-6=108$, $290-38=252$ |
| A368634 | 4 | 16 | $52-4=48$, $138-26=112$ |
| A368635 | 10 | 100 | $310-10=300$, $762-62=700$ |
| A369083 | 3 | 9 | $30-3=27$, $83-20=63$ |

These are direct consequences of the original normalized integer equations. Hanna's even and odd decompositions predate this calculation. [A368633](https://oeis.org/A368633) · [A368634](https://oeis.org/A368634) · [A368635](https://oeis.org/A368635) · [A369083](https://oeis.org/A369083)

## Coefficients from the inverse equation

Extracting both parities gives
\[
 E=1+b xEO,\qquad O=x(E^2+O^2).
\]
Put $t=x^2$ and $Y=xO$, a formal series in $t$. Then $E=(1-bY)^{-1}$ and
\[
              t=Y(1-Y)(1-bY)^2.
\]
The inverse has constant term zero and linear term one. Lagrange inversion gives, for $n\ge0$,
\[
 a_{2n+1}=\frac1{n+1}\sum_{j=0}^{n}
 \binom{2n-j}{n-j}\binom{2n+1+j}{j}b^j .
\]
For $n\ge1$ the even coefficients are
\[
 a_{2n}=\frac b n\sum_{j=0}^{n-1}
 \binom{2n-2-j}{n-1-j}\binom{2n+1+j}{j}b^j .
\]
The defining recurrence works over $\mathbb Z[b]$, which guarantees coefficientwise integrality of these polynomials before specializing $b$. In the odd formula the constant term is $C_n$, and for $n\ge1$ the coefficient of $b$ is $2\binom{2n-1}{n-1}=\binom{2n}{n}$. In the even formula the coefficient of $b$ is $C_{n-1}$. All later terms are multiples of $b^2$.

At degrees four and five the two errors are exactly $3b^2$ and $7b^2$. Their difference after subtracting twice the former from the latter is $b^2$. Any modulus valid at both degrees divides $b^2$. Combined with the forward implication, this proves optimality.

## Formal proof

The Lean proof uses no division by an index or factorial. Write $\epsilon$ for the image of $b$ and assume $\epsilon^2=0$. Let $T=xC(x^2)$, where $C=1+tC^2$, and put $K=\sum_{n\ge0}\binom{2n}{n}x^{2n}$. Then $T=x(1+T^2)$ and $(1-2xT)K=1$. Indeed $(tC)'$ has coefficient $(n+1)C_n=\binom{2n}{n}$, and differentiating $tC=t+(tC)^2$ proves the reciprocal identity before substituting $t=x^2$.

The source equations imply $\epsilon E=\epsilon$. Multiplying the odd equation by $\epsilon$ shows that $D=\epsilon(O-T)$ satisfies $D=x(O+T)D$. A series satisfying $D=xHD$ is divisible by every power of $x$, so $D=0$. Consequently
\[
 E=1+\epsilon xT,\qquad O=T+\epsilon x(K-1).
\]
The second formula follows by substituting the right side into $O=x(E^2+O^2)$ and using the same uniqueness argument. Coefficient extraction gives both claimed expressions. For the converse, Lean extracts the degree-four and degree-five coefficients directly from the integral defining equation.

The exact-modulus theorem, the four literal-source corollaries and both obstruction polynomials are formalized. The all-orders Lagrange finite sums have a written proof and an independent finite check. The check evaluated 2,050 coefficients over 25 integer parameter values, then compared the four source instances with every term in the pinned OEIS data fields. [Square-zero lift](lean/ReflectedSquareZero.lean) · [Coefficient extraction](lean/ReflectedCentralResidues.lean) · [Four source instances](lean/ReflectedPrimaryLifts.lean) · [Sharp converse](lean/ReflectedOptimalModulus.lean) · [Provenance](BOUNDARIES.md)

To replay the independent numerical comparison and the formal proof, use the pinned Discovery V checkout and its dependency project.

~~~sh
python3 research/check.py
python3 research/verify.py --release /path/to/AI-Discovery-v3 --project /path/to/formal-conjectures
~~~
