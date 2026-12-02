# Erdős #7: finite-base repunit barrier and multiplicity obstructions

Research notes, 2026-12-02. These are ordinary mathematical proofs and exact integer certificates, not Lean proofs. No claim is made to solve Erdős #7 or to establish historical priority. The source problem asks whether finitely many residue classes with pairwise distinct odd moduli greater than one can cover every integer.

## Attribution and research status

The results below were derived during this investigation and then checked against published work. They are retained as reproducible method analysis and reproofs, not advertised as new progress on the general problem.

* Michael Filaseta and Wilson Harvey, *Covering subsets of the integers by congruences*, Acta Arithmetica 182 (2018), 43-72, DOI [10.4064/aa161214-4-10](https://doi.org/10.4064/aa161214-4-10), Theorem 3.1, gives a stronger published sparse-covering statement for powers of two. Translation gives binary repunits. The even-base and finite-list adaptation is straightforward; our K=12*2^t argument is an explicit alternative construction, with no novelty claim. See `../literature/repunit_prior_art.md` for the primary source locations and precise attribution.
* Zhi-Wei Sun, *On the range of a covering function*, Journal of Number Theory 111 (2005), 190-196, DOI [10.1016/j.jnt.2004.11.004](https://doi.org/10.1016/j.jnt.2004.11.004), Corollary 1.2, already proves the nonconstant-modulo-primes conclusion of Theorem B under a more general hypothesis on divisibility-maximal moduli. The [primary manuscript](https://arxiv.org/pdf/math/0409279) also discusses consecutive-window rigidity in its introduction. The pole argument and quantitative deduction below are reproof/known-method material.

## 1. An arbitrarily thin covering of any prescribed finite collection of even-base repunit supports

For an integer d >= 2 put R_j(d) = 1 + d + ... + d^(j-1), with R_0(d) = 0.

**Theorem A.** Given any finite list of even integers d_1,...,d_s >= 2 and any real epsilon > 0, there is a finite family of residue classes a_i modulo m_i such that:

1. all m_i are odd, greater than one, and pairwise distinct;
2. every R_j(d_h), for every h and every j >= 0, belongs to the union;
3. the union has natural density less than epsilon.

In particular, for epsilon < 1 it leaves infinitely many integers uncovered. This applies to any fixed finite list of the characteristic-two prime-power bases d_h = 2^r from the repunit-support classification.

An empty list is immediate; in the proof assume s>=1.

### Divisor lemma

For every even d >= 2 and every t >= 0, if K = 12 * 2^t, then

    tau(R_K(d)) >= 2K,

where tau is the number of positive divisors.

To prove the base case, factor

    R_12(d) = A B C D,
    A = d^3 + 1,
    B = d^2 + d + 1,
    C = d^2 + 1,
    D = d^4 - d^2 + 1.

All four factors are odd and exceed one. They are pairwise coprime:

* B divides d^3 - 1, whereas A = d^3 + 1. Their gcd divides 2 and is odd.
* A modulo C is 1-d. A common divisor would divide d-1 and d^2+1, hence divide 2. Both factors are odd.
* B-C=d and gcd(C,d)=1, so gcd(B,C)=1.
* CD=d^6+1, whereas A and B each divide d^6-1. Thus gcd(A,D) and gcd(B,D) divide 2 and are odd.
* D modulo C is 3. But d^2+1 is never divisible by 3, since squares modulo 3 are 0 and 1. Thus gcd(C,D)=1.

Moreover A=(d+1)(d^2-d+1) is composite, with both displayed factors at least three. Consequently tau(A)>=3, while tau(B),tau(C),tau(D)>=2. Coprimality gives tau(R_12(d))>=24.

For general t,

    R_(12*2^t)(d) = R_12(d) * product_(h=0,...,t-1) (d^(12*2^h)+1).

Every new factor is odd, exceeds one, and is coprime to R_12(d): modulo a common divisor, d^12=1 would make the new factor equal 2. The new factors are also pairwise coprime by the same usual doubling argument: modulo d^(12*2^h)+1, a later factor equals 2. Therefore each doubling multiplies the divisor-count lower bound by at least two, giving 24*2^t = 2K.

### Building one support-covering block

Write N=R_K(d). Divisors pair as m and N/m. Since tau(N)>=2K, at least K divisors satisfy m>=sqrt(N). Choose K of them, label them m_0,...,m_(K-1), and assign

    a_j = R_j(d) mod m_j.

Every m_j is odd and greater than one. Because m_j divides R_K(d),

    R_(u+K)(d) = R_u(d) + d^u R_K(d) = R_u(d) (mod m_j).

Thus every R_u(d) is covered by the class assigned to j = u mod K. The union density is at most the sum of the class densities, hence at most

    sum_j 1/m_j <= K/sqrt(R_K(d)) <= K * 2^(-(K-1)/2).

This tends to zero as K=12*2^t tends to infinity.

### Combining finitely many bases with distinct moduli

Construct a block for each base in turn. Choose its K so large that both:

* K/sqrt(R_K(d_h)) < epsilon/s;
* sqrt(R_K(d_h)) exceeds every modulus used by previous blocks.

The first condition makes the total sum of reciprocal moduli less than epsilon. The second makes the moduli in different blocks disjoint. A finite union of congruence classes is periodic, so its natural density exists and is bounded above by that reciprocal sum. If the density is less than one, its complement is periodic with positive density and therefore infinite. This proves Theorem A.

### What this rules out, and what it does not

It rules out every argument asserting that an uncovered integer in a distinct odd residue family can always be witnessed on one of a fixed finite list of even-base repunit supports. The classes can cover all of those supports while covering arbitrarily little of the integers.

It does not rule out an adaptive base depending on the proposed covering period L. Choosing d=2^r congruent to 1 modulo odd L gives R_j(d)=j modulo L, so that support tests the entire period. Such an adaptive test is an exact restatement of the original coverage problem and supplies no obstruction by itself.

The construction uses only elementary divisibility. The earlier prime-power support theorem identifies these supports in the formal series; it is not required for the divisor proof. Novelty and literature priority are unassessed.

The same proof also covers any prescribed finite list of affine images u_h+v_h*R_j(d_h): assign residue u_h+v_h*R_j(d_h) at exponent j. The moduli and density estimates do not change. This includes shifted powers and hence the analogous sparse exceptional supports in the modulo-four result.

## 2. Coverage multiplicity cannot be constant modulo any prime

**Theorem B.** Let a nonempty finite family have pairwise distinct positive moduli m_i>1, with no parity assumption. Let c(n) count how many of its classes contain n. For every prime p, c(n) is not constant modulo p.

Choose canonical residues 0<=a_i<m_i. If c(n)=b modulo p for every n, then in F_p(x),

    sum_i x^(a_i)/(1-x^(m_i)) = b/(1-x).

Take the largest modulus M, and write M=p^e u with p not dividing u. In an algebraic closure of F_p, choose a primitive u-th root zeta (zeta=1 if u=1). The denominator 1-x^M=(1-x^u)^(p^e) has a root of exact multiplicity p^e at zeta. Its numerator is nonzero there.

For any smaller modulus m contributing a root at zeta, u divides m. If v_p(m)>=e, then M divides m, impossible for 0<m<M. Hence every other summand has strictly smaller pole order at zeta. If u>1 the right side has no pole there. If u=1, then e>=1, and its possible simple pole has smaller order than p^e. The unique highest-order pole cannot cancel. This is the contradiction.

In characteristic zero the same argument uses a primitive M-th root and simple poles. More generally the functions 1 and the class indicators with distinct moduli are linearly independent over every field: discard zero coefficients and repeat the maximum-modulus argument.

### Finite polynomial form of the certificate

Let Q be the monic least common multiple in F_p[x] of 1-x^(m_i). It includes 1-x. Let F be an irreducible polynomial whose roots are primitive u-th roots, where M=p^e u is as above. The multiplicity of F in Q is p^e, attained only by the selected denominator among those contributing that order.

After multiplying the proposed identity by Q, every term except

    x^(a_M) Q/(1-x^M)

is divisible by F. The displayed term is not divisible by F, since F does not divide x and its multiplicity has been fully removed. Thus the resulting numerator is nonzero modulo F. The finite data (p,M,e,u,F,Q) provide a polynomial certificate; the root/pole proof is the invariant explanation.

For the small family (0 mod 3),(1 mod 5),(7 mod 15), over F_2 one can take Q=1+x^15 and F=x^4+x+1. For either constant b=0 or b=1 the cleared numerator has residue x^7 = x^3+x+1 modulo F, which is nonzero.

### Integer Bezout consequence

Let L=lcm(m_i). Then

    gcd { c(n)-c(0) : 0<=n<L } = 1.

If this gcd were zero, the multiplicities would be constant; if it were greater than one, a prime divisor would make all multiplicities constant modulo that prime. Both contradict Theorem B. Consequently integers lambda_n exist with

    sum_(0<=n<L) lambda_n (c(n)-c(0)) = 1.

For a concrete input these coefficients can be obtained by extended Euclid and independently checked by that one exact integer identity. This is an existence result, not a claim that enumerating a huge period is efficient.

In particular, a distinct covering system, if it exists, must have both odd and even positive multiplicities somewhere. Theorem B excludes uniform parity; it does not exclude mixed multiplicities and therefore does not resolve Erdős #7.

## 3. A quantitative parity and overlap obstruction

Let D=deg lcm_i(1-x^(m_i)) in F_2[x], and L=lcm(m_i). Both sequences c(n) mod 2 and 1+c(n) mod 2 are nonzero by Theorem B. Each has a proper rational generating function with denominator Q of degree D and Q(0)=1. Thus its coefficients satisfy an order-D recurrence. D consecutive zero coefficients would force every later coefficient to vanish; periodicity would then force the entire sequence to vanish, a contradiction.

Every cyclic interval of D residues modulo L therefore contains at least one point of each multiplicity parity. Counting the L cyclic windows gives

    #{n mod L : c(n) even} >= ceil(L/D),
    #{n mod L : c(n) odd}  >= ceil(L/D).

If the family covers every integer, each even multiplicity is at least two. Hence the covering density must satisfy the necessary condition

    sum_i 1/m_i >= 1 + ceil(L/D)/L >= 1 + 1/D.

The degree is computable without assigning residues. For odd moduli it is

    D = sum { phi(d) : d divides at least one m_i }.

Equivalently, inclusion-exclusion using deg gcd(x^a-1,x^b-1)=gcd(a,b) gives D from gcds of subsets of the moduli. This degree identity holds in every characteristic. The proof gives a residue-independent exclusion when a proposed list has insufficient density surplus. The literature status of this elementary obstruction has not been assessed.

## 4. Reproducible finite instance

The accompanying generator constructs a 36-class family for bases 2,4,8, using K=12 for each. An independently implemented checker verifies:

* all moduli are distinct, odd, and greater than one;
* each block has exactly one assigned class for every exponent residue modulo 12;
* each assigned residue agrees with its base's affine recurrence R_(j+1)=d R_j+1;
* that recurrence returns to zero modulo the assigned modulus after 12 steps;
* the exact sum of reciprocal moduli is below 1/10;
* the integer 2 is uncovered.

The finite checks plus the proved periodic-orbit lemma certify coverage of all repunits in all three bases, not merely a finite prefix. They do not constitute a Lean proof or a covering of all integers.
