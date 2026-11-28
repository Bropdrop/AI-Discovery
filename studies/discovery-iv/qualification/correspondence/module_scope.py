"""Module-level source boundaries to accompany individual elaborated theorem types."""
scope_text = """
A186997Arithmetic | 2-adic arithmetic of the candidate leading and nonleading terms. The indices h>0, k and l have distinct upper/lower restrictions in even and odd degrees. This file does not define the OEIS series.
A186997Dominance | Finite sums whose uniquely least-valent term dominates. The distinguished term and strict inequalities are necessary; two terms of equal order can cancel.
A186997LogDerivative | Differential coefficient divisibility over integer power series is stated as ordinary divisibility, including cases with j=0. Turning it into a valuation inequality needs nonzero factors.
A186997Resolution | Combines series uniqueness, nonzero coefficients and Catalan valuations; this is the bridge to both original Bala identities. n≥2 for the even formula is essential.
A186997Series | Constructs the parent integer quartic series from the Catalan series, proves its equation and uniqueness, and expresses its coefficients as a finite difference. The explicit shift from degree N of xA to N−1 of A is substantive.
AdditionalExamplesDerivative | OEIS A397588 starts at index 1. The formal derivative equation includes a(0)=0 and establishes the uniquely normalized coefficient model, also at the formal degree 0.
AdditionalExamplesFactorial | OEIS A222013 and A222014 use different numerator/denominator exponents. Reciprocal series represent units with constant 1; finite truncation is justified degree by degree. Their two parity proofs have earlier public predecessors.
BinaryParity | Elementary integer-valued Cauchy convolution modulo two. Its zero-index offset and the unpaired even-degree term are essential for the stated iff.
CompositeSupport | Support is the nonzero residue modulo m, not being a unit. Modulus and arity exceed one; an arbitrary integer lift satisfies the indicated correction mE.
DigitAutomaton | Word evaluation tracks the least-significant-digit-first state transitions. General equivalence assumes the given outputs/zero transition where stated; individual words include leading zeros.
DigitAutomatonSeries | Dilation X→X^d models the digit system on series over a commutative semiring. Dilation/substitution has radix restrictions; its result does not classify all algebraic series.
DigitDesign | Unique normalized solutions require compatible prescribed outputs. Explicit Boolean and natural-number counterexamples refute dropping compatibility and normalization separately.
DigitDesignExample | The no-adjacent-ones sequence has three residual states and the stated scalar series law; the finite prefix is illustrative. Identification with A085357 uses its published Fibbinary characterization.
DigitIntegralLift | Mod-m reduction of an integer series is controlled by a correction precisely with a coherent digit system. It does not uniquely choose an integer lift of residue data.
DigitKernel | The finite-realization theorem applies to radix d>1 and arbitrary coefficient outputs; the state lower bound counts distinct reachable residual functions, not arbitrary duplicated states of a presentation.
FactorProducts | Degree-truncated normalized Euler factors and a separate convolution inverse equation. A parity result conditional on F,G is applied unconditionally only after ThetaExistence.
FactorProductsHigher | Normalized pair modulo 8 from its product equation and reciprocal identity. An equality of residues does not imply equality over ℤ.
FinitePicard | Finite polynomial truncation computes the requested coefficient prefix, with stated precision bounds. Results beyond the chosen cutoff require another run or the separate all-degree proof.
FrobeniusOverRing | Prime characteristic, commutative ring; Frobenius on general coefficients raises them to a power. The normalized zero/one orbit is fixed by Frobenius; nonzero support needs nontriviality.
FussValuations | Values are those of an explicitly defined binomial quotient, with exact division proved. The classical Lagrange-inversion bridge from the generating function is external to these declarations.
HannaCoefficientValuation | Conditional marked-coefficient valuation estimate with an explicit multiplicative representation. The module does not derive that representation for the source family.
HannaOddTailSharp | TailAgrees starts at odd degree five. Arbitrary integer parameters and a modulus dividing the displayed parameter difference are allowed; s=t gives universal agreement.
ImplicitCriterion | Universal identities in a mapped ring; the coefficient-detection lemmas carry algebra-map and nondegeneracy hypotheses. A finite cleared numerator test addresses only the canonical branch.
ImplicitCriterionIdeal | Divisibility by the defining polynomial, in the specified bivariate coefficient representation. Its formal variable ordering matters when translating a separate input polynomial.
ImplicitCriterionPowerSeries | Specialization to the Mathlib power-series ring. The leading residual certificate returns c; obtaining an actual first violation requires c≠0.
ImplicitCriterionWitness | Leading-coefficient witness for the chosen augmentation and fixed point. It is a formal low-order detection theorem, not existence of the originating data.
MixedArityGap | First nonzero coefficient after one at modulus p^a and arity p^r s; p∤s and a>0 are explicit. The result is about one initial gap.
ModEightAlgebra | Abstract identities in characteristic eight include normalization and auxiliary equations; one cannot insert arbitrary ring elements into hypotheses such as unit cancellation.
ModEightCoefficients | Integer coefficient recursions discharge the congruence hypotheses for Hanna’s family. The split formulas start with m≥2, and the Catalan is the t=1 family.
OEISFamily | Identifies the three signed-square integer recurrences with t=3,2,5. Clearing 2 in the t=2 equation is performed over integers before modular reduction.
OddTailModuli | Uniform agreement on the odd tail for three particular OEIS pairs, using finite witnesses for best moduli. This is not a statement at all positive odd indices.
OriginalA368635 | Relates the copied original statement’s recursive array to the generalized family. Its module is separate from the external platform proof PR file.
ParameterModuli | Uniform all-index congruence iff d divides 2(s−t); a single early coefficient is a necessary obstruction. It is distinct from odd-tail or fixed-index divisibility.
PicardPrecision | Conditional ring divisibility for errors of an iterated fixed-point map; initial precision, prime and fixed point conditions must be supplied.
PicardSharpness | Explicit normalized witnesses attain the general Picard leading term across all iterations. The quantifier is existence of witnesses, not necessity for every input.
PointedCoefficients | Abstract predecessor orbit in a type carrying 0 and 1; coefficient-value statements do not assume 0≠1 unless nonzero or support is inferred.
PrescribedCorrection | Fixing the full correction gives a unique formal series for arbitrary natural arity and modulus. The constant term is 1 plus the correction’s constant.
PrimeFrobenius | Frobenius over the prime field gives the repunit support and the equivalence after reduction of an integer series. Arbitrary moduli do not inherit this field argument unmodified.
PrimePowerGap | The first gap for pure p-power arity and positive p-adic precision; the prime-power modulus can be composite and is not a field in general.
PriorA131935 | Barker’s recurrence and generating function follow from the endpoint recurrence. Samieinia’s external counting theorem identifies its model with Khalimsky-continuous maps.
PriorA267515 | A finite automaton computation refutes a universal conjunction using the recurrence at n=62. The separate rational generating-function conjunct is not independently refuted by this theorem.
PriorA389536 | The normalized substitution equation is represented via explicit binomial contributions to B=A/x. The positive source offset and b(0)=1 disallow the zero series.
PriorA402459AllLengths | For each L≥3 it supplies one good lower square and compatible modular roots at all 3-adic precisions. The witnesses form a sequence of residues and provide no integer upper square.
PriorA402459Family | For L=132t+66 an integer gap pair satisfies size bounds but has a lower digit 2. It is excluded by the source digit condition.
PriorA402459LocalObstruction | Mod-three/mod-nine obstructions and compatible local lifts under the specified valuation hypotheses. Local necessity does not prove absolute impossibility.
PriorA402459Reduction | Formally computes the digitwise increment as a repunit shift and proves a conditional implication from lowerHalfConjecture. The antecedent remains unproved in this module.
PriorA402459ScaledBranches | Parametrizes scaled roots modulo powers of three with their exact order conditions. Multiplicity within residue classes cannot be interpreted as distinct global square pairs.
PriorA402459SingleRun | Excludes explicit one-, two-, three-position and one-run digit patterns. Combining them as restrictions on digit strings uses their elementary positional expansions.
PriorA402459SingleRunAux | Auxiliary coprimality, square-factor and power-of-three lemmas. They are necessary ingredients in sparse cases and are not a full digit obstruction.
PriorA402459SingularCases | Classifies zero-square roots and rules out the indicated odd valuation. A singular residue has to be treated separately from the two simple unit branches.
PriorA402459TwoOnes | Primitive norm descent and the two-one pattern. A valid equation for the shifted word is needed to invoke the exclusion; no statement covers arbitrary sparse words.
PriorA402459UnitBranches | Two sign branches for square roots with the unit assumptions modulo powers of three. Exact multiplicity fails for singular residues.
PriorA402459UnitLifting | Lifts the unit roots coherently and verifies their residues. The output is a 3-adic compatible family and need not be the expansion of a nonnegative integer square root.
RecurrenceCertificate | Formal algebraic elimination and differential identities with an explicit derivation and gradient-cancellation hypothesis. They are not the full OEIS sequence recurrence; no source conjecture is resolved by this module alone.
SharpArity | Exact repunit support classification in a nontrivial ring of prime characteristic, with positive arity. The first obstruction theorem separately identifies a mixed binomial residue.
ThetaCatalan | Catalan comparison means coefficientwise congruence modulo 8 for the normalized F and G; F’s positive coefficients use a shifted negative Catalan.
ThetaExistence | Unconditional integral solution and uniqueness for the normalized product/reciprocal pair of sequences. Raw OEIS A(x) is scaled and must first be converted to this normalization.
ThetaIndexDivisibility | Proves all n≥1 cross-divisibility and a sharp simultaneous bound at n=2. It does not imply absence of larger factors at particular other indices.
ThetaSeriesBridge | Connects paired unscaled and normalized series coefficientwise. Multiplying the argument by 4 and the original constant by 2 are crucial.
TwistedCoefficients | Abstract twisted predecessor recursion, with fixed 0/1 conditions for the untwisted reduction. Weighted or general Frobenius series require their own series-to-recurrence derivation.
UnscaledProducts | Unique rational S satisfying the paired product at k=−1 and integral coefficients of its auxiliary product at all integer k. This is the symmetric variable; the individual raw OEIS series and analytic products are distinct models.
"""
module_scope = {line.split(' | ',1)[0]:line.split(' | ',1)[1] for line in scope_text.strip().splitlines()}
