# How many digits a Picard substitution recovers

Let $q=p^r$ for a prime $p$ and $r\ge1$. Fix any $E\in\mathbb Z[[x]]$ and write $T(B)=1+pE+xB^q$. Its unique fixed point $A$ exists by coefficient recursion, including when $E(0)\ne0$. The integral seed $S_q=1+x+x^{1+q}+x^{1+q+q^2}+\cdots$ gives its coefficients modulo $p$. After $t$ substitutions the proven precision is
$$
p^{1+rt}x^t\mid T^t(S_q)-A.
$$
Hence $\lceil(K-1)/r\rceil$ substitutions suffice for all coefficients modulo $p^K$, for $K\ge1$. For any desired length $N$ one may compute in $(\mathbb Z/p^K\mathbb Z)[x]/(x^N)$, retaining degrees below $N$ after each substitution. [Existence, `existsUnique_prescribed_correction`](../lean/PrescribedCorrection.lean) · [Precision, `repunit_picard_precision`](../lean/PicardPrecision.lean) · [Finite polynomial computation, `finite_residues`](../lean/FinitePicard.lean)

The iteration count is sharp across the allowed corrections. For each $h\ge1$ the formal theorem exhibits a normalized solution and a single choice of $E$ for which the coefficient of $x^{h+t}$ in the error equals $p^{1+rt}$ for every $t$. Individual corrections or short prefixes can converge earlier. [Exact witness, `repunit_seed_optimal`](../lean/PicardSharpness.lean)

For the unperturbed Fuss–Catalan closed form $F_q(n)=\binom{qn+1}{n}/(qn+1)$, the classical valuation formula is $(p-1)v_p(F_q(n))+1=s_p((q-1)n+1)$, where $s_p$ sums base-$p$ digits. The Lean theorem takes the stated binomial quotient as its definition and proves integrality and the divisibility threshold for every $p^K$. The identification with the unperturbed series follows from classical Lagrange inversion. Earlier work treats valuations and finer congruences of these Fuss–Catalan numbers. [Lean declarations `digit_sum_valuation` and `pow_dvd_iff_digits`](../lean/FussValuations.lean) · [Stănică](https://doi.org/10.1016/S0022-314X(02)00125-7) · [Luca and Young](https://youngp.people.charleston.edu/pq-catalan.pdf) · [Krattenthaler and Müller](https://doi.org/10.1007/s00010-025-01195-0) · [Gessel on Lagrange inversion](https://doi.org/10.1016/j.jcta.2016.06.018)
