# Residue densities of OEIS A186997 at odd primes

Let $a_n=[x^n]A(x)$, where $A=1+xA^3+x^2A^4$. Its coefficients start $1,1,4,19,104,614$. The following are natural densities over **all** cutoffs $N$, with indices $0\le n<N$.

| Modulus | Density of zero | Density of each unit residue | Other residues |
|---:|---:|---:|---|
| 3 | $1/2$ | $1/4$ | — |
| 5 | $19/60$ | $41/240$ | — |
| 7, 11, 13 separately | $1$ | $0$ | — |
| 9 | $1/6$ | $1/12$ | $3$ and $6$ each have density $1/6$ |

Consequently $v_3(a_n)=0$, $v_3(a_n)=1$ and $v_3(a_n)\ge2$ have respective densities $1/2,1/3,1/6$. Zero density of the units at a prime does not exclude individual units, such as $a_0=a_1=1$. These conclusions follow from an exact, reproducible finite certificate and the argument below. The earlier Lean proof of Peter Bala’s formulas concerns the prime two. [Source sequence](https://oeis.org/A186997) · [Exact certificate](cartier-certificate.json) · [Verifier](cartier_a186997.py) · [Verification transcript](cartier-verification.txt)

## A rational diagonal from the source equation

Coefficients of positive degree on the right depend only on earlier coefficients, so the recurrence determines a unique integer series. Put $S=A-1$ and
$$
P(x,y)=y-x(1+y)^3-x^2(1+y)^4 .
$$
Then $P(x,S)=0$ and $P_y(0,0)=1$. Define $Q=P(xy,y)/y$ and $B=Q+yP_y(xy,y)$, with $P_y$ denoting differentiation **before** substitution. Explicitly,
$$
Q=1-x(1+y)^3-x^2y(1+y)^4,\qquad
B=Q+y-3xy^2(1+y)^2-4x^2y^3(1+y)^3.
$$
Both $Q(0,0)$ and $B(0,0)$ equal one. The source coefficient $a_n$ equals $[x^ny^n]B/Q$.

To verify this identity, take the constant term in $y$ after replacing $x$ by $x/y$ in $B/Q$. This operation extracts the diagonal generating function. The resulting expression is $1+y^2P_y(x,y)/P(x,y)$, expanded in $x$ with Laurent-series coefficients in $y$. Polynomial division by the monic $y-S(x)$ gives $P=(y-S)U$, with $U(0,y)=1$. The term $y^2U_y/U$ has zero constant term in $y$. The other term expands as $y^2/(y-S)=y+S+S^2/y+\cdots$, whose constant term is $S$. This proves the identity over the integers, before reduction at any prime. This is Furstenberg’s rational-diagonal construction. [Rowland and Yassawi, *Automatic congruences for diagonals of rational functions*](https://doi.org/10.5802/jtnb.901)

## A digit transition correct at every index

Fix a prime $p$, an exponent $\alpha\ge1$, $q=p^\alpha$ and $m=q/p$. For $0\le d<p$, the Cartier operator $\Lambda_d$ sends $\sum c_{ij}x^iy^j$ to $\sum c_{pi+d,pj+d}x^iy^j$. Work modulo $q$. The initial numerator is $B Q^{m-1}$ over denominator $Q^m$. For any numerator $T$, digit $d$ takes it to
$$
\delta_d(T)=\Lambda_d\big(TQ^{(p-1)m}\big).
$$
The denominator remains $Q^m$. Indeed $Q^p\equiv Q(x^p,y^p)\pmod p$. Binomial expansion shows that raising two polynomials congruent modulo $p^b$ to their $p$-th powers gives congruence modulo $p^{b+1}$ for every $b\ge1$. Iterating gives $Q^{pm}\equiv Q(x^p,y^p)^m\bmod q$. The latter polynomial is a unit as a formal series. Multiplication of a series by $G(x^p,y^p)$ commutes with $\Lambda_d$ after replacing that factor by $G(x,y)$. This proves the transition identity including at prime powers.

For each variable separately, the numerator degrees stay bounded by the larger of the initial degree and $m$ times the degree of $Q$ in that variable. Multiplication adds at most $(p-1)m\deg Q$ before division of the exponents by $p$. Thus there are finitely many possible numerators over the finite ring. On reaching a numerator $T$, the output is its constant coefficient, since $Q(0,0)=1$. Reading the base-$p$ digits of $n$ from least to most significant selects the coefficient at $(n,n)$ by induction on the digits. Appending zero digits preserves the output because $\Lambda_0$ preserves constant terms.

## From the finite tables to natural density

The certificate numbers distinct numerators by breadth-first traversal from the initial state, visiting digits in ascending order. Each row records its output, all its digit successors and a vector of rational numbers. The verifier recomputes the polynomial transitions from $P$. It finds exactly the following closed communicating classes; each class is labeled by the common value $g=\gcd(\mathrm{output},q)$ of its states.

| $q$ | Reachable states | Class sizes by label $g$ | Probability from the initial state by label $g$ |
|---:|---:|---|---|
| 3 | 15 | $1:4,\ 3:1$ | $1:1/2,\ 3:1/2$ |
| 9 | 174 | $1:36,\ 3:4,\ 9:1$ | $1:1/2,\ 3:1/3,\ 9:1/6$ |
| 5 | 34 | $1:8,\ 5:1$ | $1:41/60,\ 5:19/60$ |
| 7 | 49 | $7:1$ | $7:1$ |
| 11 | 137 | $11:1$ | $11:1$ |
| 13 | 186 | $13:1$ | $13:1$ |

For independent uniform digits, each closed class is absorbing as a set. Every state reaches a closed class by a word of length at most the total number of states $M$. Hence the probability of remaining outside all closed classes after $kM$ digits is at most $(1-p^{-M})^k$. The probability of absorption into a given label is the unique function of the state that takes the specified zero-or-one values on closed classes and equals the average of its $p$ successors elsewhere. Uniqueness follows by iterating the averaging equations and applying the transient bound. The verifier checks every rational equation and the boundary assignments. At modulus three the fifteen initial-to-terminal probabilities for the unit class, in the certificate's state order, are
$$
(1/2,0,3/4,3/4,0,0,1,1/4,1,1,1/4,1,0,1,1).
$$

For each integer $u$ coprime to $q$, the certificate gives a permutation of the states of each terminal class that commutes with every individual digit transition and multiplies every output by $u$ modulo $q$. Each terminal class is strongly connected and contains a self-loop. The random-digit walk within it therefore converges to its unique stationary distribution. For completeness, choose a loop state. From any source state go to it, repeat its self-loop, and then go to any target. One common sufficiently large length works for all pairs. A power of the transition matrix is therefore strictly positive. Its rows share positive mass in every entry, giving a strict contraction of total variation distance on probability measures and convergence to the unique stationary distribution. Every scalar permutation preserves this distribution by uniqueness.

After $b$ random low digits the distribution is arbitrarily close, as $b$ tends to infinity, to the mixture of the stationary distributions of the terminal classes with the verified absorption probabilities. To see this, split the $b$ steps at $\lfloor b/2\rfloor$. The transient probability there tends to zero, and the remaining steps mix the mass already in each class. The mixture is invariant under the indicated scalar permutations. Any fixed string of additional high digits preserves each class, commutes with its scalar permutations, and cannot increase total variation distance. Consequently the scalar-invariance conclusion holds uniformly over **every** possible string of high digits. The unit group modulo $q$ acts transitively on the residues with any fixed gcd $g$, so all such residues have the same share of that class's mass. For example the six units modulo nine each receive $(1/2)/6=1/12$.

Partition $[0,N)$ into complete blocks of $p^b$ consecutive indices starting at multiples of $p^b$, and a leftover block of size below $p^b$. In a complete block the low digits are uniform and the high digits fixed; zero padding is valid. For fixed $b$ the incomplete block contributes at most $p^b/N$. First let $N$ tend to infinity, then increase $b$. The uniform estimate proves the stated natural densities for every sequence of cutoffs.

## Reproduction, limitations and prior work

Run the following command with Python 3. It uses exact integer and rational arithmetic from the standard library. The program regenerates the complete certificate and compares it byte for byte. It also checks all six digit machines against coefficients $0$ through $400$ calculated independently from the quartic source recurrence.

    python3 -B cartier_a186997.py

The distributions differ at the primes examined. In particular units need not have density zero, and a positive unit density need not equal $1/2$. Nor do the index digits obey an ordinary Lucas product for the source sequence at $p=3$: $5=(12)_3$, but $a_5=614\equiv2$ whereas $a_1a_2=4\equiv1\bmod3$. The algorithm applies at every prime power. The tabulated density proof uses the closed-class and symmetry certificates for exactly the six displayed moduli. It makes no distribution claim at unexamined moduli. No end-to-end Lean theorem for these densities is asserted here.

Cameron and Yildiz developed the source generating function. Yildiz proved its binary parity law. Furstenberg’s diagonal method and Rowland and Yassawi’s prime-power automaton method predate this computation. Searches for A186997 with “density”, “modulo 3”, “automatic”, “truth table” and “Dyck paths” did not locate earlier exact tables for these densities. This search does not establish priority. [Cameron and Yildiz](https://arxiv.org/abs/1106.4443) · [Yildiz](https://arxiv.org/abs/1106.5187) · [Birmajer, Gil, McNamara and Weiner](https://arxiv.org/abs/1602.03550) · [Rowland and Yassawi](https://arxiv.org/abs/1310.8635)
