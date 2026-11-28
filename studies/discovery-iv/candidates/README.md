# Central coefficients and two open valuation questions

The geometric coefficient theorem classifies every positive alphabet size. An independent search found an earlier proof and Lean formalization of its full power-of-two direction. Two different problems, Luschny’s factorial-weighted zigzag valuation and Bala’s split-prime asymptotic, remain open in the sources reviewed. The finite checks and partial results below distinguish them from the previously solved geometric problem.

## A402341 and an exact width classification

For a positive integer q, let a_q(n) be the coefficient of x to the power floor((q−1)n/2) in (1+x+…+x^(q−1))^n. All q=2^r satisfy

    v₂(a_q(2m)) = s₂((q−1)m)   for all m≥0.

Conversely, every other positive q fails at m=1. Indeed a_q(2)=q. The number of trailing ones in q−1 is v₂(q), so it equals the total number of ones in q−1 exactly when q is a power of two. This includes q=1 and handles the zero exponent. The natural polynomial coefficient is positive and every assertion, including the converse, is kernel-checked. [All exponents at dyadic widths](../lean/CentralGeometric.lean) · [Every positive width classified](../lean/CentralWidth.lean)

Sajid Khan Hussain’s November 17, 2026 entry conjectures the q=16 case and states that it had been checked through n=1500. The Omega Institute published a Lean proof for q=16 on November 26, with an explicit discussion of the then-unchecked extension to other widths. The ndesmo/leaning repository contained a proof for every q=2^r on November 27 at 17:54 UTC and a Lean proof at 23:10 UTC. Its pinned notes and Lean source have the power-of-two width as hypothesis. I did not find the necessity statement there. It follows immediately by evaluating exponent two. No first-proof claim is made for the classification or method. [Hussain’s conjecture](https://oeis.org/A402341) · [Omega Institute proof](https://the-omega-institute.github.io/trureturing-mdbook/Problems/oeis-a402341-hussain-central-coefficient-valuation.html) · [Earlier all-widths-of-the-form-2^r proof](https://github.com/ndesmo/leaning/pull/72) · [Earlier all-r Lean proof](https://github.com/ndesmo/leaning/pull/98) · [Pinned earlier source](https://github.com/ndesmo/leaning/blob/1bc85d8d817a26d9589a2a98b169c0fac40e076d/halfline_lt/Proofs/Central2adic.lean)

### Proof mechanism

Call an integer polynomial B weighted when 2^s₂(j) divides its jth coefficient. Since s₂(i+j)≤s₂(i)+s₂(j), products preserve this property. In B² each positive-degree coefficient obtains an extra factor of two. Terms off the diagonal come in equal pairs; the term at j=2i>0 on the diagonal contributes at least 2s₂(i)≥s₂(j)+1 powers of two.

For any B of degree at most D/2 set Φ_D(B)=∑ b_j x^j(1+x)^(D−2j). This homogeneous transform carries a product at widths D,E to the product at width D+E. Set B₀=1 and B_{h+1}=B_h²−2T^(2^h). Then Φ_(2^h)(B_h)=1+x^(2^h), by (1+x^N)²−2x^N=1+x^(2N). Each B_h is weighted because s₂(2^h)=1. Their product B for h=0,…,r−1 has constant coefficient one and represents the geometric polynomial with 2^r terms.

At M=(2^r−1)m the center of the even power is

    Σ_{j=0}^M [T^j]B^(2m) · binom(2(M−j),M−j).

The j=0 term has order s₂(M), by the central binomial valuation. The others have order at least 1+s₂(j)+s₂(M−j)≥1+s₂(M), or are zero. The unique-minimum lemma finishes. The formal geometric and central-coefficient bridge is independent of the earlier source files. It uses the new weighted-polynomial and unique-minimum modules supplied with Discovery IV.

A second calculation checks the change of basis directly. For every d≥0 the geometric polynomial equals ∑ⱼ (−1)^j binom(d−j,j)x^j(1+x)^(d−2j), with 0≤2j≤d. Both expressions satisfy P_d=(1+x)P_{d−1}−xP_{d−2}, starting with 1 and 1+x, by Pascal’s identity. At d=2^r−1, the orders of these binomials equal s₂(j). Indeed Legendre gives s₂(j)+s₂(d−2j)−s₂(d−j), and the last two digit sums agree by r-bit complementation and s₂(2j)=s₂(j).

## A402435 and the factorial-weighted zigzag convolution

Peter Luschny, November 19, 2026, gives the offset-zero prediction f(n). The valuation assertion starts at n=1. Let E(j) be the Euler zigzag numbers and b(0)=b(1)=1. Kurkov’s factorial-weighted sequence has the exact recurrence

    b(n+2)=Σ_{j=0}^n binom(n,j)^2 j! E(j) b(n+1−j).

The conjecture states v₂(b(n))=n+1−f(n). For odd n, f(n)=1+s₂(n), so the predicted order equals v₂(n!). At positive even n its values are 3 in residue classes 0,2,8,10 modulo 16, 2 in classes 4,12, zero in class 6, and 1 in class 14. Separately f(0)=1. [Piecewise source](https://oeis.org/A402435) · [Original convolution and factorial recurrence](https://oeis.org/A386381)

The attached computations use the modified Entringer triangle independently of the displayed convolution. Exact integer values agree from n=0 through 50. Running that triangle modulo 2^2050 verifies the valuation for every 1≤n≤2048. A single diagonal b(n) outside the residue 2^e modulo 2^(e+1), where e=n+1−f(n), would refute the claim. The uniform precision used above controls every such residue in the tested range.

No general proof was identified. The November 2026 prior proof of divisor propagation for ordinary Euler zigzag numbers covers a different assertion in A386381. Searches checked A402435 by exact identifier, author and linked convolution, including all-state GitHub issues/PRs and indexed arXiv, Zenodo and TrureTuring results. The confidence applies to this precise lookup scope. [Prior propagation theorem](https://www.trureturing.org/research/oeis-a386381-ordinary-euler-totient-propagation/) · [GitHub search snapshot](verification/github-search.json)

## A363410 and split-prime cancellation

Peter Bala, June 1, 2023, defines integers U_n,V_n by ∏_{k=1}^n(1+k√−2)=U_n+V_n√−2; the entry is V_n, with offset zero and V₀=0. The precise split-prime conjecture asks for v_p(V_n)∼n/(p−1) at every rational prime p congruent to 1 or 3 modulo 8 as n tends to infinity. The source refers to Moll’s conjecture 5.5 for a different quadratic product. Google DeepMind’s formal-conjectures PR 8372 specifically identifies the new split-prime limit as open and its target declaration contains a proof placeholder. [Source and Moll paper link](https://oeis.org/A363410) · [Formal conjecture](https://github.com/google-deepmind/formal-conjectures/pull/8372)

**A sharp partial result.** Fix such a p, choose α∈Z_p with α²=−2, and put W_±(n)=∑_{k≤n}v_p(1±kα). For each j≥1 exactly one residue class k modulo p^j makes the corresponding factor divisible by p^j. Moreover v_p(1±kα)≤log_p(1+2k²), by multiplying the conjugate factors. Consequently there are O(log n) possibly nonempty levels. Each level contributes n/p^j with absolute counting error at most one. Extending the geometric sum to infinity adds O(1), giving W_±(n)=n/(p−1)+O_p(log n).

Since 2α is a p-adic unit, v_p(V_n)≥min(W₊,W₋) with equality whenever these two quantities differ. Take arbitrarily large k satisfying 1+kα=0 modulo p. Then W₊ strictly increases at k and W₋ stays unchanged, since 1−kα=2 modulo p there. The two orders cannot be tied at both k−1 and k. Infinitely many n therefore attain the lower envelope with V_n≠0. This proves liminf v_p(V_n)/n=1/(p−1) along nonzero terms; it also holds with the extended convention v_p(0)=+∞.

The outstanding issue is the size of the extra cancellation at tied orders. To establish the full limit one must show that it is o(n) and handle any zero terms under the chosen valuation convention. An infinite subsequence whose order exceeds n/(p−1)+εn for fixed ε>0 would refute the limit. Experiments at five split primes verify the lower bound and equality off ties for every 1≤n≤300. The tests also exhibit ties with genuine extra divisibility, so omitting cancellation gives an incorrect proof. Exact-ID and related-product searches identified the prior conjecture and formal statement; no proof of this precise limit was found in the reviewed sources.

## Search and verification

The reproducible screen reads the catalog assertion text and then the primary OEIS definition and offset. It filters for valuation terminology, candidate generating-function or product definitions, and a conjectural qualifier in the original record. Eighteen entries passed from 18,452 rows; five were individually reviewed and the previously settled A066357 was added as a status control. A155200 has earlier published proofs, A334958 has a prior manuscript, and A402341 has the published proofs above. The screen deliberately excludes many phrasings and its textual markers do not establish that a result is open. [Detection code](screen.py) · [Search results](verification/screen.json) · [Exact checks](check_candidates.py) · [Recorded outputs](verification/numeric-checks.txt)

The frozen records come from OEIS revision 091a90f51479669655f4e46343867ea2abd5d4ff, with contributor credits in every source file. The matching catalog is data/extra2.json at open-math-agents revision 738f7fc3f583c63f8be17d069927ee9c1aa64363. The assertions reported here were examined November 28, 2026. [OEIS data revision](https://github.com/oeis/oeisdata/tree/091a90f51479669655f4e46343867ea2abd5d4ff) · [Pinned catalog](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/738f7fc3f583c63f8be17d069927ee9c1aa64363/data/extra2.json) · [OEIS license](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement)

```sh
python3 check_candidates.py
python3 -m unittest -v test_discovery
python3 screen.py /path/to/extra2.json /path/to/oeisdata/seq
```
