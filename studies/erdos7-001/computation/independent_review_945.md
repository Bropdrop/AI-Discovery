# Independent review of the period-945 optimum

Reviewed 2026-12-02. Scope: `coverage_exact_945.py`, `verify_945.cpp`, their recorded positive and negative-control outputs, `coverage_prefix_bound.py`, `fiber_caps.py`, the witness, and `README.md` (initially named `PROOF_945.md`). This is a source and mathematical review, not a Lean kernel check. I did not repeat the full search; I independently checked the witness by generalized-CRT inclusion–exclusion.

**Verdict:** I found no correctness gap in the normalization or integer pruning. For the stated domain—at most one residue class for each nontrivial divisor of 945—the completed searches and matching witness support **M(945)=754**. The reductions preserve the unrestricted maximum in that finite domain, rather than merely optimize a specially chosen subclass.

## 1. Normalization is complete

Write Q=945=3^3*5*7. There are exactly (3+1)(1+1)(1+1)-1=15 nontrivial divisors.

1. **Missing classes:** adding one class for each missing divisor cannot reduce the union. The augmented family remains admissible. Thus the maximum over partial families equals the maximum over complete divisor families.
2. **Prime residues:** choose t with t congruent to the selected prime-class residues modulo 3, 5, and 7. CRT supplies t. Translation x -> x-t is a permutation modulo Q and changes those three classes to residue zero without changing any modulus or union size.
3. **Discarded non-unit residues:** after that translation, if p divides both d and its chosen residue a, then a mod d is wholly contained in the already selected class 0 mod p. Replacing it with any residue coprime to rad(d) loses no covered point. Applying this to each nonprime modulus establishes that an optimum exists among the retained choices. This is a dominance argument, not an assertion that every original choice was a unit. The code correctly tests coprimality with rad(d), not unnecessarily with 105.
4. **Residue 1 modulo 9:** the preceding step makes a_9 invertible modulo 9. Choose u congruent to a_9^{-1} modulo 9 and to 1 modulo 5 and 7. A CRT solution is coprime to 945, including its extra factor of 3, so multiplication by u permutes residues modulo 945. It fixes each prime-zero class and maps the 9-class to 1. It preserves every other modulus and its unit-residue option set.

Every original family therefore has a normalized family covering at least as many residues. Every normalized family is itself admissible. These two facts give equality of the maxima. No compatibility or disjointness assumption was introduced.

## 2. Upper bound and implementation

The prime-zero classes leave U={x mod945: gcd(x,105)=1}, with |U|=(27-9)*4*6=432, and cover 513 residues. Both programs list exactly the other twelve nontrivial divisors.

For covered V contained in U, let b_d(V) be the largest number of elements of U minus V in one allowed class modulo an unchosen d. Any completion adds at most sum_d b_d(V): each selected class contributes at most its individual maximum, and counting overlaps more than once only increases this bound. Hence pruning at |V|+sum_d b_d(V)<=754-513=241 is sound.

Python's masks stay within U, so `full ^ covered` is its genuine complement. Its special case for d=945 is exact: an allowed class is a singleton of U, giving maximum 1 if anything remains and 0 otherwise. C++ computes the same quantities using membership lists and correctly restores multiplicities on backtracking. Its integer quantities are far below overflow. Both enumerate every remaining option whenever not pruned. At a leaf above the threshold, they return a counterexample, not success. Timeout paths also return failure, so interruption cannot be reported as a proof.

Recorded successful runs have 55,786 Python nodes and 81,758 C++ nodes, with no timeout. The target-753 negative controls correctly fail. The implementations use different representations and orders, but share the same mathematical reductions; Section 1 independently justifies those shared reductions. The floating-point MILP is unnecessary for the upper bound.

## 3. Separate witness check

For the fifteen-class witness in the C++ source and README, I checked each nonempty subset by the generalized CRT: compatibility is equivalent to a_i=a_j modulo gcd(d_i,d_j), and a compatible subset has intersection size 945/lcm(d_i). Inclusion–exclusion gives:

| Subset size | Signed intersection total |
|---:|---:|
| 1 | +975 |
| 2 | -234 |
| 3 | +13 |
| 4 or more | 0 |

There are 36 compatible nonempty subsets in total. Thus the union has 975-234+13=754 elements, independently of either program's residue-scan implementation. The matching lower bound closes the optimum claim.

## 4. Scope and prior-art qualification

This excludes only families whose moduli divide 945, far below the current general-support frontier. It is not a solution of Erdős #7 and is not Lean formalization. Mathematical novelty is not established.

There is also an explicit overlapping recent claim: Chengyi Fang's *Exact covering deficits and exclusive residue classes for divisor families*, Hexagon version 1, 2026-11-29, states a minimum-deficit formula for all 3^a*q*r. At a=3, q=5, r=7 it gives 490-324+13+12=191, equivalently M(945)=754. Source: <https://hexagonmath.org/2611.01337v1>. That preprint is labeled primarily AI-generated and says its sponsor has not independently checked the proofs. Its proof was not audited here. It is nevertheless relevant prior-art evidence, so no claim that this exact finite value is newly discovered is justified by the present work.

## Reviewed source identities

SHA-256 of `coverage_exact_945.py`: `64f295051833b489c54f75510c2b423faed249d30e9e6bdeeb0a6b1d7cefdf54`.

SHA-256 of `verify_945.cpp`: `ca9be287d058731894501cc9b7a77cb1eb1b6f7443e7a21f943a27d555210f81`.
