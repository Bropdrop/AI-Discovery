# Exact maximum coverage for period 945

## Result and scope

Let `M(945)` be the largest number of residues in `Z/945Z` that can be covered
by a family with at most one congruence class for each divisor `d > 1` of 945.
Two integer-only enumerators, using different representations and branching
orders, establish

\[
M(945)=754.
\]

Consequently every such family leaves at least **191 of the 945 residues**
uncovered. This is an exact finite computational result. It is **not a Lean
proof** or a solution to Erdős #7. Stronger nonexistence results for bounded
numbers of prime factors already exist.

### Prior-art correction: independent reproduction, not a new value

Chengyi Fang's November 29, 2026 preprint, *Exact covering deficits and
exclusive residue classes for divisor families*,
[Hexagon 2611.01337v1](https://hexagonmath.org/2611.01337v1), already states a
formula for the minimum uncovered count for every period `3^a*q*r`, with
distinct primes `q,r >= 5`:

\[
\Delta=(n+1)qr/2-n(q+r)+(n-1)/2+D_a,\qquad n=3^a,
\]

where `D_1=0`, `D_2=3`, and `D_a=4*3^(a-2)` for `a>=3`. Substitution of
`a=3`, `q=5`, and `r=7` gives

\[
14\cdot35-27\cdot12+13+12=191.
\]

Thus the exact value established by our two enumerators **overlaps this
earlier preprint** and must be described as an **independent reproduction**.
We have checked the displayed formula and its specialization, but have **not
audited the preprint's general proof**. Its page describes primarily
AI-generated work and states that its sponsor has not independently checked
the proofs. Our completed finite certificate neither validates the general
formula nor changes that review status.

## Complete normalization argument

1. Add a class for every missing nontrivial divisor of 945. This cannot reduce
   the union, so it suffices to maximize over all fifteen moduli.
2. The moduli 3, 5 and 7 occur. By the Chinese remainder theorem, a translation
   makes all three of these classes have residue zero.
3. If the residue of a class modulo `d` is divisible by a prime `p | d`, that
   entire class is already contained in the fixed zero class modulo `p`.
   Replace this redundant class with any residue coprime to the radical of
   `d`. The union cannot shrink. Thus it suffices to consider these coprime
   residues for every remaining modulus.
4. The class modulo 9 now has residue `a` coprime to 3. Choose a unit `u`
   modulo 945 such that `u*a = 1 (mod 9)` and `u = 1 (mod 5)` and `(mod 7)`.
   CRT supplies such a unit. Multiplication by `u` permutes `Z/945Z`, preserves
   the three fixed prime classes, and normalizes the class modulo 9 to
   residue 1. It preserves every other modulus and its allowed residue set.

These steps preserve or increase covered cardinality and include every
original family. No unproved assumption of disjointness is used.

## The exact upper bound

The three fixed prime classes cover 513 residues. The remaining universe is

\[
U=\{n\in\{0,\ldots,944\}:\gcd(n,105)=1\},\quad |U|=432.
\]

The remaining moduli are

`9, 15, 21, 27, 35, 45, 63, 105, 135, 189, 315, 945`.

For a partial choice covering `V subset U`, and each unchosen modulus `d`, set

\[
b_d(V)=\max_{\gcd(a,\operatorname{rad}(d))=1}
 |\{n\in U\setminus V:n\equiv a\pmod d\}|.
\]

Every extension of that partial choice covers at most

\[
|V|+\sum_d b_d(V)
\]

residues of `U`. This is an upper bound because it allows each remaining
class its individually best new contribution and ignores overlaps among
those future contributions.

The enumerators branch over every allowed residue unless that exact integer
upper bound is at most 241. The completed search therefore proves that no
normalized family covers more than `513 + 241 = 754` residues.

- Python: integer bitsets; 55,786 visited nodes; 1.89 seconds in the recorded
  run; complete, no timeout.
- C++: arrays of residue memberships, direct integer counts, a different
  modulus order, and ascending rather than greedy residue ordering; 81,758
  visited nodes; 0.16 seconds in the recorded run; complete, no timeout.

Both replays deliberately reject the false proposed upper bound 753 and
produce explicit counterexamples. These are negative controls, not additional
mathematical assumptions.

## Matching lower bound

The following fifteen classes cover exactly 754 residues, checked directly by
testing every integer from 0 through 944:

| Modulus | Residue |
|---:|---:|
| 3 | 0 |
| 5 | 0 |
| 7 | 0 |
| 9 | 1 |
| 15 | 2 |
| 21 | 2 |
| 27 | 4 |
| 35 | 1 |
| 45 | 7 |
| 63 | 5 |
| 105 | 8 |
| 135 | 13 |
| 189 | 76 |
| 315 | 11 |
| 945 | 16 |

The upper and lower bounds match. A numerical MILP also found a different
754-residue witness, but neither its floating-point bound nor its reported
optimal status is needed for this result.

## Reproduction

From this directory:

```sh
python coverage_exact_945.py --target 754 --seconds 45
python coverage_exact_945.py --target 753 --seconds 45
g++ -O2 -std=c++17 verify_945.cpp -o verify_945
./verify_945 754
./verify_945 753
```

For target 754, both outputs must say `certified: true` and `timed_out: false`.
For target 753, both must say `certified: false`, `timed_out: false`, and give
a nonempty counterexample. The C++ program independently checks the matching
754-residue witness on every run.

## Companion parameterized bound

`support_shearer.py` implements exact rational independent-set polynomials for
mixed prime supports after removing pure prime-power classes. It reproduces
an uncovered-density lower bound of `1/32` for prime support `{3,5,7,11}`.
For `{3,5,7,11,p}` with prime `p >= 23`, it gives

\[
\text{uncovered density}\ \ge\frac{15p-311}{480(p-1)}>0.
\]

At `p=23` this is `17/5280`, whereas the simple conditional union bound is
negative. All 32 prime-subset polynomial checks at `p=23` are strictly
positive; larger `p` decreases the event-probability bounds. These are
restricted applications of established Shearer/covering methods and carry
no novelty claim. They do not handle the difficult fifth-prime cases
`p=13,17,19`, nor arbitrary prime supports.
