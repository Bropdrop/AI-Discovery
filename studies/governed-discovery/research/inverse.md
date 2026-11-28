# Digit sections determine the smallest deterministic system

Fix a radix $d\ge2$ and a sequence $a(n)$. Its $d$-kernel consists of the distinct sequences $n\mapsto a(d^e n+s)$, where $e\ge0$ and $0\le s<d^e$. In a machine that reads the least significant digit first, reading digit $r$ replaces a sequence $b$ by its section $n\mapsto b(dn+r)$. A kernel element thus serves as a state, and its value at zero serves as its output. The finite-kernel characterization of automatic sequences is classical. [Allouche and Shallit, *Automatic Sequences*, chapter 6](https://www.cambridge.org/core/books/automatic-sequences/B092437A099192BA22DE4CF638142558) · [Allouche, Shallit and Yassawi](https://doi.org/10.1016/j.exmath.2021.08.001)

For transitions $\delta(q,r)$ and prescribed outputs $o(q)$, the condition $o(\delta(q,0))=o(q)$ is necessary and sufficient for a unique normalized solution of
$$
F_q(x)=\sum_{r=0}^{d-1}x^r F_{\delta(q,r)}(x^d),\qquad F_q(0)=o(q).
$$
Each prescribed output takes values in a commutative semiring. With finitely many distinct sections, the canonical machine reaches all of them, and every finite deterministic digit machine realizing the sequence has at least that many states. The state count is for this digit model. [Normalized solutions, `unique_series_iff`](../lean/DigitDesign.lean) · [State bound and realization, `state_lower_bound` and `finite_realization_iff`](../lean/DigitKernel.lean)

The indicator of the binary integers without adjacent ones has three distinct sections. They record whether the preceding digit was zero, the preceding digit was one, or a forbidden pair has already occurred. Thus its series satisfies $F(x)=F(x^2)+xF(x^4)$, and three states are necessary. This is the published Fibbinary set and its characteristic sequence. [Lean declarations `minimal_three` and `scalar_series`](../lean/DigitDesignExample.lean) · [OEIS A003714](https://oeis.org/A003714) · [OEIS A085357](https://oeis.org/A085357)
