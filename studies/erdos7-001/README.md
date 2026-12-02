# Erdős #7 — research checkpoint E7-001

**Date:** 2026-12-02. **Overall problem:** OPEN.

This checkpoint investigates the Erdős–Selfridge question: can finitely many
residue classes with pairwise distinct odd moduli greater than one cover every
integer? It contains written proofs, exact finite computations, a literature
audit, and a precise account of what the connection to the existing repunit
support work does and does not establish. It does not solve the problem.

## Results

| ID | Result | Verification | Historical assessment |
|---|---|---|---|
| E7-001-A | Any prescribed finite list of even-base repunit sequences can be covered by distinct odd moduli with arbitrarily small total reciprocal sum. | Complete written divisor construction; independent exact certificate for bases 2, 4, 8. | Binary version is contained in a stronger published Filaseta–Harvey theorem; the extension is straightforward. No novelty claim for this formulation or proof. |
| E7-001-B | Coverage multiplicity for distinct moduli greater than one is nonconstant modulo every prime. | Written pole proof, with finite polynomial interpretation. | Known: Sun, Corollary 1.2 (2005), in greater generality. |
| E7-001-C | Maximum covered residues for moduli dividing 945 is exactly 754; at least 191 remain uncovered. | Two integer-only exhaustive programs, matching explicit witness, separate review of all symmetry reductions and CRT inclusion–exclusion. | Independently reproduced; overlaps Fang's November 29, 2026 preprint formula. Its general proof was not audited here. |
| E7-001-D | For prime support contained in {3,5,7,11,p}, p prime and p >= 23, uncovered density is at least (15p-311)/(480(p-1)). | Written Shearer reduction and exact rational polynomial certificates. | Restricted application of established methods; no novelty claim and weaker in scope than recent broader results. |
| E7-001-E | If D is the degree of the common polynomial denominator and L the period, any cover must have reciprocal sum at least 1 + ceil(L/D)/L. | Written recurrence and counting argument. | Elementary consequence of known multiplicity variation; priority not established. |
| E7-001-F | In the completed, normalized setting with 3*5*7*11 dividing the period, some pair among the classes modulo 15, 21, 33 has conditional intersection at least 1/231 after all pure-power exclusions. | Written CRT and shared-deletion proof, separately reviewed. | Elementary joint-residue constraint; no novelty claim or improvement to the general frontier. |

None of these claims is marked FORMALLY_PROVED. No Lean build, axiom audit, or
independent Lean declaration replay was performed for this checkpoint.
Automated collaborators reviewed the mathematics and separate programs; this
is not independent human peer review.

## Relation to the existing published work

The pinned [repunit-support dossier](https://github.com/Bropdrop/AI-Discovery/blob/a22af692d0e7cefafe7703ee366c78372e6bcf89/preservation/v0.4.0-rc.1/BOYD-THEOREM-001.md)
classifies when an implicit power series has repunit support. In characteristic
two, the nondegenerate prime-power bases are d = 2, 4, 8, ... and the supports
are R_j(d) = (d^j-1)/(d-1), including R_0(d)=0.

The new investigation tests whether these supports can detect every gap in an
odd residue family. They cannot when the bases are fixed in advance and finite
in number. Our explicit 36-class certificate covers every repunit in bases
2, 4, and 8 while its union has density at most

    345381948454 / 5520464631045 = 0.06256392741141803...

It therefore leaves more than 93.7436% of integers uncovered. The integer 2 is
an explicit hole. Each infinite sequence is certified by a full periodic
affine orbit, not by checking a prefix.

The written theorem makes this density arbitrarily small for any prescribed
finite list of even bases. This is a limitation of a proposed coverage test;
it neither contradicts nor extends the earlier support classification. That
classification concerns where series coefficients are nonzero. The covering
problem concerns whether every integer belongs to at least one residue class.

An adaptive base does test the whole period: for an odd candidate period L,
choose d=2^r with d=1 modulo L. Then R_j(d)=j modulo L. This recovers the original
finite covering problem and supplies no additional contradiction by itself.

## Exact finite benchmark

For every family whose distinct nontrivial moduli divide 945,

    maximum covered = 754 of 945; minimum uncovered = 191 of 945.

The optimal family and complete proof of the search reductions are in
[computation/README.md](computation/README.md). The Python search completed
55,786 nodes; the separate C++ implementation completed 81,758 nodes. Both
reject the deliberately false upper bound 753 by producing a checked
754-residue counterexample. All arithmetic in the upper proof is integer.

The [separate review](computation/independent_review_945.md) checks that every
original family is represented after translation, replacement of redundant
classes, and unit scaling. It verifies the lower-bound witness by generalized
CRT and inclusion–exclusion: 975 - 234 + 13 = 754. A numerical MILP helped find
a witness, but its floating-point bound is not used to prove optimality.

This finite case is useful as a reproducible benchmark for methods that retain
residue compatibility. Its noncoverage lies well inside already studied
restrictions; it is not a new frontier for Erdős #7.

## A concrete overlap constraint

The [joint CRT note](computation/JOINT_CRT_CONSTRAINT.md) retains information
that an independent bound on each class discards. After completion and
normalization, the classes modulo 15, 21, and 33 choose between only two
nonzero remainders modulo 3, so some pair agrees. Conditional on avoiding all
pure prime-power classes, every nonzero residue modulo an odd prime p has
mass at least 1/p under the original uniform CRT product measure. Therefore
some pair has intersection mass at least 1/(3*7*11)=1/231.

The marginal proof tracks the same deletion in the numerator and denominator;
bounding them separately loses strength. The bound is uniform in finite
prime-power exponents. It improves the elementary four-prime uncovered-density
estimate from 1/40 to 323/12320, but remains below the Shearer estimate 1/32.
It cannot simply be added to that Shearer estimate or carried through arbitrary
later reweighting. This identifies a concrete constraint to retain in a
stronger proof, without claiming to have closed the global problem.

## What remains open

To settle #7 in the negative, one must prove that **every** admissible finite
family has an uncovered integer, without restricting the prime support,
prime-power exponents, period, or choice of residues. A positive resolution
would instead require an explicit admissible family covering its entire
period.

For the algebraic route, the missing assertion is a zero of the full
integer-valued multiplicity c(n). Nonconstant parity only distinguishes even
and odd multiplicities; it does not distinguish c(n)=0 from c(n)=2. The
repunit theorem above blocks any proof that uses a fixed finite list of those
supports as a universal gap detector.

For the overlap route, a finite maximum must be converted into a valid bound
under the conditional measures and unbounded exponent tails of a general
proof. Uniform-density bounds cannot simply be substituted into an arbitrary
reweighted fiber. The source audit records a concrete comparison barrier in a
recent rank-nine preprint and the additional joint-residue information a
future argument would have to retain.

## Literature and scope

The [frontier audit](literature/frontier.md) separates established publications,
recent preprint claims, and unaudited external proof packages. In particular,
Schroeder's September 2026 preprint reports a Lean proof that any odd distinct
cover must have at least nine distinct prime divisors in its period, with no
bound on their exponents. That external Lean package was not rebuilt here.

The [repunit prior-art note](literature/repunit_prior_art.md) identifies
Filaseta–Harvey's stronger binary theorem and explains the even-base extension.
The [945 review](computation/independent_review_945.md) records the overlapping
Fang formula. Historical priority and proof verification are separate questions.

## Reproduce the exact checks

Requirements: Python 3.10+ and a C++17 compiler (`g++` or `clang++`). The proof
replay uses only the Python standard library and the C++ standard library.
From this directory:

```sh
python verify_all.py
```

The command compiles the C++ checker in a temporary directory, runs both
integer searches and their negative controls, verifies the infinite repunit
orbit certificate, and checks the exact rational Shearer certificates. It
fails on a timeout, incomplete search, invalid witness, or mismatched claim.

[results/checkpoint_replay.json](results/checkpoint_replay.json) records the
integration replay and hashes of the checked inputs. `MANIFEST.sha256` records
the delivered files. The mathematical proofs and the applicability of the
normalization and Shearer reductions remain written proofs; running software
does not independently formalize those arguments.

Optional exploratory scripts retain the earlier coarse bound and MILP search.
The MILP requires NumPy and SciPy and is not invoked by `verify_all.py`.

## Provenance

Prepared for Stackbleed's AI-Discovery research using ChatGPT, with parallel
automated derivation, computation, literature checking, and mathematical review.
The intended research base is commit
`a22af692d0e7cefafe7703ee366c78372e6bcf89`. This checkpoint adds a separate study;
it is not a versioned mathematical release or a claim of a new solution.
