# Independent review of the A186997 arithmetic

The two signed binary correction formulas, the prime-power density proof for the six listed moduli, and the all-prime composition transfer have valid written arguments. The checks below include singular inner series and large carry runs. They supplement the proofs with finite computations. These three results are distinct from the existing Lean theorem for Bala’s original two valuations.

## Signed corrections

In the even-degree expansion the term indexed by 1 has excess order $1+v_2(h(h-1))$. At index 2 the extra product $(h-2)(h+1)$ is even. For indices at least 3, the index minus its own valuation is at least two. This proves strict separation for the correction to the odd source coefficient, including its first admissible case $h=2$.

In odd degree at odd $h$, indices 1 and 2 tie. In their exact rational sum the cubic factor is congruent to four modulo eight, all denominator factors are odd, and the other nontrivial power of two is in $h^2-1$. Terms with an index at least 3 also contain $h^2-9$, divisible by eight. The pure Catalan term wins at $h=3$ and lies strictly above the combined pair at odd $h$ from five onward. For even $h$ the index-one term wins alone. The separate $h=1$ values check directly.

For an independent source calculation set $T=xA^2$. The defining equation yields $A=(1+T^2)/(1-T)$ and $T=x((1+T^2)/(1-T))^2$. Lagrange inversion therefore gives the positive sum

$$
a_n=\frac1{2n+1}\sum_{0\le j\le n/2}\binom{2n+1}{j}\binom{3n-2j}{n-2j}.
$$

The test computes each integer sum directly. Both signed corrections agreed at 1,044 indices, including consecutive parameter values around powers of two through 4,096. The largest source index was 8,194. [Independent source test](review.py) · [Transcript](review.txt)

## Odd-prime residue densities

The Furstenberg diagonal follows from the unique formal root $S=A-1$ with invertible partial derivative at the origin. Dividing $P(x,y)$ by $y-S(x)$ leaves a unit. After the diagonal substitution, $y^2/(y-S)$ contributes $S$ to the constant term, and the unit factor contributes zero. Raising the denominator congruence through prime powers justifies the Cartier transitions.

Aperiodicity and irreducibility mix each closed class. For arbitrary high digits, the resulting deterministic map preserves every class and commutes with each of its scalar permutations. It can change the state distribution while preserving equality of the output masses within each gcd class. Its total-variation operator norm is at most one. The error from the random low-digit block is consequently uniform over arbitrary high digits. Decomposing an arbitrary initial interval into aligned blocks and one remainder proves natural density over all cutoffs.

I reran the independent dense-polynomial certificate checker for all six moduli. The positive source expression also agreed with all 6,264 sampled Cartier outputs. [Certificate replay](dense-certificate-review.txt) · [Residue predictions](review.txt)

## All-prime transfer

For a positive residue $r<p$, differentiating $H^{pk}$ and using that the coefficient index is coprime to $p$ yields the extra factor $p^{1+v_p(k)}$. At the last summand the remaining coefficient is the selected coefficient of $H'/H$ modulo $p$. Every earlier summand has excess at least $(ep-1)\ell$, which is positive. If that logarithmic coefficient vanishes there can be further cancellation, and the theorem correctly promises a lower bound.

For Catalan input and odd $p$, the denominator $pk+2j$ is congruent to $2r$ modulo $p$. In the binomial numerator the complementary addend is always $ph+r$. If $2r\ge p$, the units carry continues through all trailing digits $p-1$ of $h$, independently of the earlier-summand index. The last summand realizes precisely that common lower bound, so the strict separation remains valid after the correction. The comparison for returning the term $u$ in $u-W$ is sufficient. A tie can increase the order or even give zero.

Separately, a coefficient recurrence from differentiating a power checked 3,360 values across five integer inner polynomials at each of five primes. This included 1,536 singular branches. All earlier summands satisfied the asserted strict gap. The carry test included $h=p^6-1$ at four odd primes. [Transfer test](transfer_review.py) · [Transcript](transfer-review.txt)

## Reproduction

Pass the arithmetic study’s `cartier-certificate.json` to `python3 -I review.py`. Run `python3 -I transfer_review.py` for the separate transfer checks. The density transcript was produced by the study’s independently written `check_density_certificate.py`. The file `reviewed-inputs.sha256` identifies the three manuscripts and certificate examined.
