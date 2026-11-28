# A finite digit machine for rational power-series diagonals

Let $p$ be prime, $a\ge1$, and $q=p^a$. For bivariate polynomials $P,Q$ over $\mathbb Z/q\mathbb Z$ with $Q(0,0)=1$, let $A=P/Q$ be their formal quotient. The machine in `finite_rational_diagonal` reads the base-$p$ digits of $n$, least significant first, and returns the exact coefficient $[x^ny^n]A$. Every finite digit word is covered, including the empty word and words with extra high zero digits.

This formalizes a classical rational-diagonal construction. Eric Rowland and Reem Yassawi give prime-power automata and several applications in *Automatic congruences for diagonals of rational functions* (2015). [Published paper](https://doi.org/10.5802/jtnb.901)

## States and transitions

Put $m=p^{a-1}$, start at $T_0=P Q^{m-1}$, and set $b=\max(\deg T_0,m\deg Q)$, using total degree. A state is a numerator polynomial $T$ of degree at most $b$ in each of the two variables. For digit $d$, multiply $T$ by $Q^{(p-1)m}$, keep exactly the exponents $(pi+d,pj+d)$, and replace each such exponent by $(i,j)$. The output is the constant coefficient of the final state. The number of available states is at most $q^{(b+1)^2}$.

To see why the denominator stays fixed, let $\Lambda_d$ denote the digit section. The Cauchy product gives
$$
\Lambda_d(F(x,y)G(x^p,y^p))=(\Lambda_d F)(x,y)\,G(x,y).
$$
The identity $Q^{pm}(x,y)=Q^m(x^p,y^p)$ over $\mathbb Z/q\mathbb Z$ follows by lifting integer coefficients. Modulo $p$ it is Frobenius. Each subsequent $p$-th power raises the precision by at least one additional factor of $p$. This argument works for arbitrary multivariate power series. Thus if a current series $U$ has numerator $T$ over $Q^m$, the numerator of $\Lambda_d U$ over $Q^m$ is exactly the polynomial from the stated transition.

Before a section, neither partial degree exceeds $b+(p-1)m\deg Q\le pb$. Afterward, each is at most $b$. Recording the $(b+1)^2$ coefficients gives an injection of the state space into the set of coefficient tables over the residue ring, proving the stated bound. The invariant at the empty word and the section law at a new low digit prove the result for all words.

## Lean interface

| Module | Main result |
| --- | --- |
| `MultivariateCartier.lean` | `section_mul_expand` and `rational_transition` for arbitrary dimensions and commutative coefficient rings |
| `CartierPrimePower.lean` | `frobenius_denominator` and `prime_power_transition` for every prime power and arbitrary power series |
| `CartierDigitMachine.lean` | `word_correct` for state families implementing the numerator update |
| `FinitePolynomialBox.lean` | Injectivity of bounded coefficient tables and finiteness of bounded polynomials over finite rings |
| `FiniteCartierMachine.lean` | `finite_rational_diagonal` on all words and `finite_rational_diagonal_nat` for every natural index |
| `CartierStateBound.lean` | `box_state_card_le` gives the explicit state bound |

The machine declaration is noncomputable in Lean because it uses Mathlib power-series coefficients and polynomial truncation. Its transitions involve only polynomial arithmetic, residue extraction and finite coefficient tables. The supplementary Python program implements those operations directly.

## Verification

The clean replay used Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. All six modules were rebuilt and each replayed with `leanchecker`. The transitive axiom audit covered 37 theorem declarations and allowed only `propext`, `Classical.choice`, and `Quot.sound`. [Replay transcript](../dossiers/cartier/verification/clean-replay.txt)

With the pinned Lean binaries on `PATH` and the pinned dependency checkout prepared, run the following commands from this directory. The first command checks the six source hashes, the public verifier and the dependency lock, and builds in a fresh temporary directory. The second checks 30 rational series at indices 0 through 64 against independent coefficient division, including a central-binomial closed formula for each tested modulus.

```sh
python3 -I verify.py --baseline /path/to/AI-Discovery/studies/governed-discovery --project /path/to/formal-conjectures
python3 -I check_cartier.py
```
