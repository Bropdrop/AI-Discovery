# A divisibility relation between two reciprocal theta series

Paul D. Hanna introduced the reciprocal generating functions with coefficients $F_n$ and $G_n$ listed in OEIS A268300 and A268301, both indexed from zero. His February 2016 revisions give the two parity conjectures and the related questions on integral parameters. His later triangle A355870 records a Catalan row-sum identity and a specialization connecting the triangle to A268300. Those published identities already imply the two parity patterns. [A268300 revision 11](https://oeis.org/history/view?seq=A268300&v=11) · [A268301 revision 2](https://oeis.org/history/view?seq=A268301&v=2) · [A355870](https://oeis.org/A355870)

For every $n\ge1$, the normalized integer sequences satisfy
$$
4^n\mid F_n+G_{n-1}.
$$
At $n=2$ the sum is $119-7=112=7\cdot4^2$, so a factor of two cannot be added uniformly. The formal sources construct the normalized sequences from their product equations, connect them to the unscaled symmetric series coefficient by coefficient, and verify the divisibility for all positive indices. [Normalized sequences](../lean/ThetaExistence.lean) · [Unscaled coefficient identity, `theta_symmetric_coefficient`](../lean/ThetaSeriesBridge.lean) · [Divisibility and exact example, `theta_index_divisibility` and `theta_sharp_index_two`](../lean/ThetaIndexDivisibility.lean)

Jacobi's triple product supplies the classical bilateral-series/product background. The historical evidence establishes dates of specific OEIS statements and identities. The available searches do not determine first publication of the all-index modulus. [NIST DLMF, equation 20.5.9](https://dlmf.nist.gov/20.5.E9) · [Public source record](../history/public-evidence.md)
