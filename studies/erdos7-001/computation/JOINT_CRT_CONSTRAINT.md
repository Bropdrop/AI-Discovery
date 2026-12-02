# A concrete joint CRT constraint for the next method

This is an elementary structural constraint to retain in a stronger coverage
bound. It is not a solution to Erdős #7 and no novelty is claimed. In
particular, Fang's earlier [exclusive-assignment
criterion](https://hexagonmath.org/2611.01337v1) already highlights related
prime co-occurrence obstructions. The point here is to spell out a uniform
quantitative constraint that the scalar bounds in our checker omit.

## Setting

Take a finite family with distinct odd moduli whose least common multiple is
`L`, with `3*5*7*11 | L`. Enlarge it to one class for every nontrivial divisor
of `L`. Normalize prime classes to residue zero by a CRT translation and
replace any mixed class contained in a zero prime class by a coprime residue.
Completion and these replacements cannot decrease the covered set. The
translation relabels the integers and preserves coverage and density; it need
not preserve literal set inclusion. Consequently a uniform uncovered-density
bound proved for the completed, translated, modified family also bounds the
uncovered density of the original family from below.

In particular the classes modulo 15, 21 and 33 are present after completion.
If one has a residue divisible by one of its prime factors, its original
class is already covered by the retained zero class for that prime. Replacing
it by any residue coprime to its modulus therefore loses no covered integer.
This explicitly justifies the nonzero residue assumption used below.

For every prime `p | L`, remove all pure `p^a` classes. Let `R_p` be the
remaining set of the `p`-primary coordinate, and let `R` be the product of
the `R_p`. Each `R_p` has positive density, so conditional probability on `R`
is defined and the prime coordinates remain independent.

All probabilities here start with the **uniform measure on `Z/LZ`** and then
condition on this product complement of the pure-power classes. The bounds
are not asserted for arbitrary later reweightings, nonuniform sieve measures,
or further conditioning on mixed classes. Such a transfer would require an
additional proof.

## A surviving residue has uniformly positive mass

Fix a nonzero residue `b (mod p)`. The class modulo `p` removes none of it.
Let `x` be the absolute density removed from this residue by higher pure-power
classes, and `y` the absolute density removed from the other nonzero residues.
Overlaps are counted only once in `x` and `y`. All higher pure-power classes
together can remove absolute density at most

\[
T_p=\sum_{a\ge2}p^{-a}=\frac1{p(p-1)},
\qquad 0\le x\le T_p,\quad y\ge0.
\]

The exact conditional mass of the chosen residue is

\[
\frac{1/p-x}{(p-1)/p-x-y}
\ge \frac{1/p-x}{(p-1)/p-x}.
\]

For `p>2`, the expression on the right decreases as `x` increases. Its value
at `x=T_p` is

\[
\frac{1/p-T_p}{(p-1)/p-T_p}=\frac1p.
\]

Thus every nonzero residue has conditional mass at least `beta_p=1/p`.
The denominator is positive because the surviving marginal density is at
least `(p-2)/(p-1)`. The estimate remains valid if pure-power classes overlap
and is uniform over all finite exponents in `L`. Keeping finite geometric
tails can sharpen it, but is unnecessary for the bound here. Tracking the
same deletion in numerator and denominator is essential: bounding them
separately would give the weaker `(p-2)/(p-1)^2`.

## Three classes force a surviving pairwise overlap

The classes modulo 15, 21 and 33 each choose a nonzero residue modulo 3,
so each chooses one of only two values, 1 and 2. At least two choose the
same value. Their residues modulo the other two primes are automatically
compatible by CRT.

For the compatible pair with moduli `3q` and `3r`, its intersection inside
`R` has conditional probability at least

\[
\beta_3\beta_q\beta_r.
\]

For `{q,r}` a two-element subset of `{5,7,11}`, the smallest such bound is

\[
\beta_3\beta_7\beta_{11}
=\frac13\frac17\frac1{11}=\frac1{231}.
\]

Thus at least one of these three pairs has intersection probability at least
`1/231` after all pure-power exclusions. If `B_{3,q}` groups all remaining
classes whose prime support is exactly `{3,q}`, its intersection with the
corresponding `B_{3,r}` is at least as large.

For the union of all mixed-support events this yields the valid improvement

\[
\Pr\left(\bigcup_S B_S\mid R\right)
\le \sum_S\Pr(B_S\mid R)-\frac1{231}.
\]

Only one forced pair is deducted. Subtracting all pairwise overlaps without
controlling triple and higher intersections would be invalid. A forest of
event-intersection edges is one way to combine several deductions safely:
for any forest, its induced subgraph on the active events has at most one
fewer edge than vertices in each nonempty component.

## What remains to turn this into a general attack

The finite 945 enumeration shows the benefit of retaining simultaneous
residue choices, but does not by itself prove a uniform infinite-family
statement. A transferable method would need to:

1. Keep the residue labels on shared prime coordinates (and, for higher
   powers, compatible labels on successive levels of each prime-power
   residue tree), instead of only the maximum mass of each event.
2. Bound the joint realizable intersections of those events uniformly in the
   prime-power heights. The geometric-tail estimate above handles one
   simple instance of this obligation.
3. Combine the forced intersections without overcounting them, and bound
   the contribution of every other mixed modulus and every additional prime.
4. Prove that the resulting uncovered-density lower bound stays positive
   throughout the intended unbounded parameter family. A positive local
   overlap does not suffice when the remaining total capacity can exceed one
   by a larger amount.

The `1/231` deduction is too small on its own to handle all difficult prime
supports. Its role is to identify a concrete compatibility condition missing
from the scalar independence-polynomial relaxation. A restricted theorem
that only repeats existing bounded-prime nonexistence results must still be
labelled as such.

## Finite-exponent refinement and sharpness of the single-pair constraint

If the largest power of `p` dividing `L` is `p^e`, replace the infinite tail
by

\[
T_{p,e}=\sum_{a=2}^{e}p^{-a}
=\frac{1-p^{1-e}}{p(p-1)}.
\]

The same numerator-and-denominator argument gives the sharper marginal bound

\[
\Pr(b\bmod p\mid R_p)
\ge\frac{1/p-T_{p,e}}{(p-1)/p-T_{p,e}}
=\boxed{\frac{(p-2)p^{e-1}+1}{(p-2)p^e+1}}.
\]

For `p=3,e=3`, this is `5/14`. For `e=1`, it is `1/(p-1)`, as expected
when only the zero class modulo `p` has been removed.

The finite marginal estimate is attained by a direct construction. Fix a
nonzero `b (mod p)`. For each `a=2,...,e`, choose the pure-power class

\[
b+\sum_{j=1}^{a-2}p^j\pmod{p^a},
\]

where the sum is empty at `a=2`. All these classes lie in `b (mod p)`.
They are pairwise disjoint: when a higher-index class is reduced modulo
`p^a`, its residue differs from that of the displayed `p^a` class by
`p^(a-1)`. Hence the removed mass is exactly `T_{p,e}`, all of it in the
chosen nonzero residue. In the notation above, `x=T_{p,e}` and `y=0`.
As `e` grows, the conditional mass tends down to `1/p`, so that uniform
marginal constant cannot be increased using these assumptions alone.

For the three **individual classes** modulo 15, 21 and 33, choose residues

\[
11\pmod{15},\qquad 1\pmod{21},\qquad 1\pmod{33}.
\]

The classes modulo 21 and 33 use residue 1 modulo 3, while the class modulo
15 uses residue 2. Thus the only compatible pair among these three is the
21/33 pair. Concentrate the higher pure-power removals in residue 1 for
each of the primes 3, 7 and 11 using the construction above. As those three
exponent bounds increase, the conditional intersection of the 21/33 pair
tends to

\[
\frac13\frac17\frac1{11}=\frac1{231},
\]

and both other pair intersections stay empty. This establishes sharpness
of the uniform guaranteed **single-pair intersection constant for these
three individual classes** after pure-power conditioning. It does not
establish sharpness for the grouped support events, the complete covering
union, or a global uncovered-density bound.

## Effect on the concrete union and Shearer certificates

For prime support `{3,5,7,11}`, the original conditional union gap is `4/45`
and the pure-power survivor density is at least `9/32`. The forced overlap
therefore improves that particular density estimate from `1/40` to

\[
\frac9{32}\left(\frac4{45}+\frac1{231}\right)
=\boxed{\frac{323}{12320}}\approx0.02622.
\]

Our exact Shearer certificate already gives `1/32 = 0.03125`, so the best
available bound in this package does not improve.

For support `{3,5,7,11,ell}`, with a fifth prime `ell >= 13`, the improved
conditional union gap is

\[
\boxed{\frac{323}{3465}-\frac{23}{9(\ell-2)}}.
\]

It is still negative for the tested primes 13, 17, 19, 23 and 29. At 29 it
equals `-134/93555`. Its first positive prime case remains 31, which already
passed the original union bound. The Shearer calculation already handles
the cases 23 and 29. Consequently this one-pair deduction changes no best
certificate or tested exclusion threshold in the package.

The `1/231` saving cannot simply be added to a Shearer lower bound. Combining
the joint residue constraint with that stronger relaxation requires a new
argument; the calculation above modifies only the elementary union bound.
