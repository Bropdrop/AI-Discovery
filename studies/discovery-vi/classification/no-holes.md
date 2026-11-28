# An infinite polynomial-source support contained in the repunits fills every repunit

Put $R_d(k)=1+d+\dots+d^{k-1}$ for $d\ge2$, $k\ge1$. Let $m\ge1$, $P(Y)\in(\mathbb Z/m)[Y]$, $P(0)=c$, and $S=xP(S)$. Suppose the nonzero coefficients of $S$ occur at arbitrarily large indices, and each such index equals some $R_d(k)$. Then **every** $R_d(k)$ carries a nonzero coefficient.

More precisely, put $q=m/\gcd(m,c)$. There exists a prime $p\mid q$ with $p\nmid c$, $d=p^r$, $r\ge1$. With $b=[Y^d]P\;c^{d-1}\bmod p$, we have $b\ne0$ and
$$
       [x^{R_d(k+1)}]S\equiv c\,b^k \pmod p\qquad (k\ge0).
$$
Thus every prescribed coefficient survives in the reduction of the original series at the same prime. The formula determines residues at this prime. Composite-modulus coefficients can carry other information. [Formal source theorem](../lean/CompositeRepunitNoHoles.lean)

## Proof

Let $B=1+\sum_{j\ge0}[Y^{j+1}]P\,c^jY^{j+1}$ and $T=xB(T)$. Substitution and uniqueness give $S=cT$. The finite-support criterion says that $S$ would be a polynomial if every $p\mid q$ divided every $[Y^{j+1}]P\,c^j$. Since $S$ has unbounded support, choose a violating prime $p$ and index $j$. The reductions $\bar B,\bar T$ modulo $p$ have $\bar T=x\bar B(\bar T)$ with a nonconstant driver of slope one. The polynomial degree obstruction over a field proves that $\bar T$ has unbounded support. For every $n$, a zero of $S_n=cT_n$ implies $q\mid T_n$, hence $p\mid T_n$. The support of $\bar T$ is therefore contained in that of $S$. [Prime witness](../lean/PrimeSupportWitness.lean)

Apply prime-field repunit rigidity to $\bar T$. For an arbitrary degree and radix this yields $d=p^r$, forces $\bar B=1+bY^d$ with $b\ne0$, and gives $[x^{R_d(k+1)}]\bar T=b^k$ at every repunit. Since $d\ge2$ and $b=[Y^d]P\,c^{d-1}\bmod p\ne0$, we have $p\nmid c$. Multiplying $\bar T$ by $c$ in the field now yields the nonzero residues of $S$. The prime-field step uses the pinned in-project source coefficient machine, the foreign-base finite automaton obstruction, and the polynomial degree descent; the final theorem has no hypothesis supplying a machine or a prime.

## Boundaries

* General algebraicity permits infinitely many holes. Over $\mathbb F_2$, let $E=\sum_{j\ge0}x^{R_2(2j+1)}$. Its indices are $1,7,31,127,\ldots$. Advancing from one such index to the next sends $n$ to $4n+3$, so Frobenius gives $E=x+x^3 E^4$. The theorem rules out every representation of this series as $E=xP(E)$ with a polynomial driver over $\mathbb F_2$.
* A constant driver of nonzero slope has support $\{1\}$, proving the need for unboundedness.
* With $m=8$ and $P=2+Y$, the solution $2x/(1-x)$ has unbounded support at every positive index. Containment in the repunits is essential.
* With $m=6$, $d=3$ and $P=2+4Y^3+3Y^9$, every coefficient of $S$ is even, so the degree-nine term makes zero contribution modulo 6. Modulo 3 the reduction of $P$ equals $2+Y^3$ and Frobenius supplies every ternary repunit. The actual driver over the composite ring can have degree strictly greater than $d$.
* For $m=15$, $P=3+2Y^5$, the active prime is 5 and the residues at the successive base-5 repunits are $3,1,2,4,3,\ldots\pmod5$. The reduction modulo 3 is identically zero.

[Independent examples](../dossiers/no-holes/tests/check_examples.py) · [Transcript](../dossiers/no-holes/verification/examples.txt)

## Related results

Christol, Kamae, Mendès France and Rauzy proved the correspondence between algebraic series over a finite field and finite automata for their coefficients. Krattenthaler and Müller give methods for congruences modulo prime powers that include Fuss–Catalan sequences, using sparse power series supported at powers of the prime. These results concern related automaticity and congruence mechanisms. The targeted search for sparse, repunit-supported implicit series found no prior formulation of this all-slopes, composite-modulus implication. Its historical priority remains undetermined. [Christol and collaborators, 1980](https://www.numdam.org/item/BSMF_1980__108__401_0/) · [Krattenthaler and Müller, 2025](https://doi.org/10.1007/s00010-025-01195-0)
