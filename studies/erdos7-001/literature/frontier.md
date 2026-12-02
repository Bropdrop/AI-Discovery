# Erdős #7: source audit and research boundary

Checked 2026-12-02. This is a working evidence note, not a claim that the problem is solved. No external proof package was rebuilt in this audit. No paid computation or remote mutation was performed.

## Immediate prior-art finding: multiplicity modulo primes

Zhi-Wei Sun, **On the range of a covering function**, Journal of Number Theory 111 (2005), 190–196, DOI [10.1016/j.jnt.2004.11.004](https://doi.org/10.1016/j.jnt.2004.11.004).

- Readable primary manuscript: <https://arxiv.org/pdf/math/0409279>, final v2 dated 2004-09-21.
- Publisher record: <https://www.sciencedirect.com/science/article/pii/S0022314X04002586>.
- Corollary 1.2, manuscript page 3: if the moduli maximal under divisibility are distinct, the range of the covering multiplicity is contained in no nontrivial residue class. In particular, for every prime p some x satisfies w(x) != w(0) modulo p. No coverage hypothesis or odd-modulus hypothesis is needed.
- Remark 1.2 explicitly distinguishes this from the Erdős–Selfridge question.

Consequently, the proposed conclusion gcd{w(x)-w(0): x in Z}=1, for a nontrivial finite family of distinct moduli, is already a consequence of Sun's published theorem. A new pole proof or Lean implementation should be described as a reproof/formalization unless a separate novelty assessment identifies something more. It is not a new necessary condition for #7. The one-class case with modulus greater than one is elementary.

## Established published background

1. Hough and Nielsen, **Covering systems with restricted divisibility**, Duke Mathematical Journal 168 (2019), 3261–3295, DOI [10.1215/00127094-2019-0058](https://doi.org/10.1215/00127094-2019-0058): some modulus is divisible by 2 or 3. Thus an odd covering would have 3 dividing its lcm, without requiring modulus 3 itself. Author PDF: <https://mathdept.byu.edu/~pace/CoveringHough_web.pdf>.
2. Balister, Bollobás, Morris, Sahasrabudhe and Tiba, **The Erdős–Selfridge problem with square-free moduli**, Algebra & Number Theory 15 (2021), 609–626, DOI [10.2140/ant.2021.15.609](https://doi.org/10.2140/ant.2021.15.609): odd distinct squarefree covers do not exist. Institutional record identifying peer review: <https://ora.ox.ac.uk/objects/uuid%3A3c55267c-60be-4652-89a7-db3db5f62c25>.
3. The same five authors, **On the Erdős covering problem: the density of the uncovered set**, Inventiones Mathematicae 228 (2022), 377–414, DOI [10.1007/s00222-021-01087-5](https://doi.org/10.1007/s00222-021-01087-5). Primary manuscript: <https://arxiv.org/abs/1811.03547>. Theorem 1.4's odd-cover restriction 9|Q or 15|Q is also identified in the newer primary papers below. The journal identity was checked; that particular proof was not replayed here.

## Recent preprints that change the practical frontier

### Schroeder: nine primes, superseding eight

Michael Schroeder, **Nine Prime Divisors in Odd Distinct Covering Systems**, original 2026-09-13, revised 2026-09-15, version 1.0.1, DOI 10.5281/zenodo.22759614.

- Companion: <https://michaelschroeder.ai/research/NinePrimeSupport/companion>
- PDF: <https://michaelschroeder.ai/research/NinePrimeSupport/nine_prime_support_zenodo_v1.0.1.pdf>
- Source/certificate ZIP: <https://michaelschroeder.ai/research/NinePrimeSupport/nine-prime-support-1.0.1.zip>
- Release note: <https://michaelschroeder.ai/research/NinePrimeSupport/README.md>

Theorem 1.1 claims omega(Q)>=9, with arbitrary exponents and residues. Corollary 1.3 gives Q>=9,704,539,845. Appendix C gives uncovered natural density at least 1/1,002,375 for arbitrary families supported on at most eight primes. Section 11 reports end-to-end Lean endpoints `Rank9.nine_prime_support_of_integer_cover`, `Rank9.strengthened_lcm_lower_bound_of_integer_cover`, and `Rank9.uncovered_density_of_integer_family`, with only `propext`, `Classical.choice`, and `Quot.sound`. This audit read the paper; it did not reproduce those reported checks. Publication is a preprint, not evidence of peer review.

The end of Section 10 diagnoses a barrier to adding prime 29 with unchanged geometry: even cap retuning leaves comparison charge >=34.099 against reserve 33.75 in the specified terminal state. This diagnostic is outside Lean. It restricts the particular comparison, not the actual existence question.

### Schroeder: at least four prime factors in some modulus

**Noncoverage for Distinct Odd Moduli with at Most Three Prime Divisors**, version 1.0, original 2026-09-09, revised 2026-09-15, DOI 10.5281/zenodo.22760638.

- Companion: <https://michaelschroeder.ai/research/ThreePrimeDivisors/companion>
- PDF: <https://michaelschroeder.ai/research/ThreePrimeDivisors/three_prime_factors_per_modulus.pdf>
- Source ZIP: <https://michaelschroeder.ai/research/ThreePrimeDivisors/three_prime_factors_complete.zip>

Theorem 1.1 excludes families whose individual moduli each use at most three distinct primes, with no bound on the total prime support or exponents. The companion reports Lean theorem `Erdos7.noncoverage_at_most_three_prime_factors` and the three standard axioms above. A separate written Theorem 1.2 says a hypothetical cover needs a modulus having at least four prime factors, all at most 10^9; that extension is outside Lean. Its probability reserves are for a constructed measure, not a uniform natural-density bound. These are author-reported preprint results, not independently rebuilt here.

### Dai, Li, Li and Yi

**On the moduli of distinct covering systems**, arXiv:2611.15110, submitted 2026-11-11.

- Primary record: <https://arxiv.org/abs/2611.15110>
- Primary PDF: <https://arxiv.org/pdf/2611.15110>

The indexed primary abstract claims 45|Q and minimum modulus at most 9 for any odd distinct cover, using distortion and directional-convex comparison. The complete primary PDF was not accessible through the research tool during this audit. Treat these as preprint claims pending direct proof inspection, not as a newly audited dependency. In particular, 45 dividing the lcm does not assert one modulus is divisible by 45.

### Gokalp

**Odd covering systems: a lower bound for the lcm, new divisibility constraints, and a correction to a lemma of McNew and Setty**, 2026-11-27, DOI 10.5281/zenodo.24587641.

- Deposit: <https://zenodo.org/records/24587641>
- Exact PDF URL: <https://zenodo.org/records/24587641/files/odd_covering_note.pdf?download=1>
- Indexed metadata: <https://aixiv.online/abs/2611.03226> (aiXiv is not arXiv).

The indexed abstract claims Q>11,486,475; 11 possible Q<=10^8, all divisible by 315; and 315|Q or 2025|Q or 3375|Q. It also reports a correction restricting McNew–Setty Lemma 4.10 to the Shearer region. The deposit and PDF were inaccessible here; no code or correction proof was audited. The index labels its reproduction status unverified and links no repository. Do not assume the correction or use the allegedly corrected lemma as a dependency without inspecting the source.

## Consistency and consequence for research allocation

For the finite benchmark, Chengyi Fang's *Exact covering deficits and exclusive
residue classes for divisor families*, Hexagon v1, 2026-11-29,
<https://hexagonmath.org/2611.01337v1>, states a formula for all periods
3^a*q*r. At a=3, q=5, r=7 it gives minimum deficit 191 and maximum coverage
754 at period 945. The general proof was not audited here. The present exact
enumeration independently reproduces that value; it is not a novelty claim.
See `../computation/independent_review_945.md` for the source and reduction audit.

The listed claims do not contradict each other. A stronger necessary condition can make another paper's candidate list redundant without making that paper false. Conditional on Schroeder's rank-nine result, every candidate period <=10^8 is already excluded. All three Gokalp divisibility alternatives imply 45|Q, so they are consistent with Dai et al. The lower bound 9,704,539,845 already appears explicitly in Schroeder; multiplying the first nine odd primes and a repeated factor of 3 is not a new result.

Avoid treating any of the following as new progress: a small-period sweep, excluding at most eight prime factors, excluding at most three factors per individual modulus, proving nonconstant covering multiplicity modulo a prime, or retuning the same scalar comparison without changing its information.

## Precise next research target

For the repunit route, preserve the complete integer-valued covering multiplicity and original modulus provenance. Reduction modulo p alone proves a statement of Sun's type; it does not force a zero multiplicity. Covering one repunit orbit also does not imply coverage of all integers. The useful next lemma would force `min w = 0` under odd distinct moduli while retaining this positivity information, rather than merely force variation of w.

A finite exploratory target tied to a documented frontier is the rank-nine paper's terminal state A1, eta=14, when adding prime 29. Test an extra joint residue/projection constraint that the current geometric comparison discards, using exact rational arithmetic, and ask whether it lowers that comparison obstruction. This is an experiment with a clearly identified missing ingredient, not a promised proof. A successful finite calculation still needs a general admissibility lemma and uniform control of exponent tails before any new rank-ten theorem could be claimed. No such lemma or novel rank improvement has been established in this audit.
