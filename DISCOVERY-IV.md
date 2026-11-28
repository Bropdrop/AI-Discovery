# Governed Discovery IV

**Independent qualification and arithmetic frontiers · v0.2.0-rc.1**

The complete public v0.1.0-rc.1 candidate at commit `1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d` is preserved as the parent research tree. This branch adds a mathematical source review, fresh Lean verification, publication drafts, and arithmetic results. [Qualification and scope](studies/discovery-iv/qualification/correspondence/README.md) · [Release and reproduction](releases/v0.2.0-rc.1/README.md) · [Six-axis registry](registry/discovery-iv.json)

### Exact powers of two in A186997

Peter Bala posed two exact valuation conjectures in OEIS in 2016. Starting from Hanna’s defining equation, the preprint proves both by isolating a summand of strictly least 2-adic order. Its odd-index formula holds from index one. The even-index Catalan formula starts at index four. Yildiz had proved the parity pattern in 2011. The literature search found no earlier independent proof of either exact formula in the material examined. [Preprint PDF](publications/a186997/a186997.pdf) · [OEIS contribution draft](publications/a186997/oeis-contribution.txt) · [Standalone Lean project](publications/a186997/formal-package/README.md) · [Historical search](studies/discovery-iv/history/A186997-priority.md)

Two refinements describe the original sequence at different levels. Lean proves a binomial distribution of the exact binary orders on dyadic blocks. An exact finite-state certificate gives the natural densities of 3-adic orders zero, one and at least two as **1/2, 1/3 and 1/6**. The density calculation uses two implementations of the polynomial transitions, rational harmonic equations, and a written proof covering arbitrary cutoffs. A further written result determines what happens after the leading Catalan term is cancelled, including an exceptional index in the even case. [Dyadic theorem](studies/discovery-iv/arithmetic/a186997-histogram.md) · [Residue-density proof](studies/discovery-iv/arithmetic/odd-prime-densities.md) · [Signed congruences](studies/discovery-iv/arithmetic/next-binary-order.md)

### General theorems and open questions

For $B=1+xB^d$ the gcd of coefficients two through $N+1$ equals $d/\gcd(d,\operatorname{lcm}(1,\ldots,N))$. Lean proves this for every positive $d,N$. The earlier arity classification carries the provisional internal designation **BOYD-THEOREM-001**. The notes credit its Frobenius and binomial antecedents. A separate written theorem explains how exact valuations pass through a class of compositions at all primes. [Prefix gcd and history](studies/discovery-iv/arithmetic/boyd-001.md) · [Composition theorem and its hypotheses](studies/discovery-iv/arithmetic/composition-transfer.md)

The geometric-polynomial result related to A402341 has an earlier all-power-of-two-width proof and Lean implementation. The new file also proves that every excluded width fails at exponent two. A402435 and A363410 remain open in the sources reviewed. For A363410 a partial result determines the lower limit and isolates the cancellation that a proof of the full limit must control. [Candidate definitions, prior work, tests and limits](studies/discovery-iv/candidates/README.md)
