# Composite support from primary automata

Let $m$ be a positive integer and let $A$ be a formal power series over $\mathbb{Z}/m\mathbb{Z}$. For every index $n$, the coefficient of degree $n$ in $A$ is nonzero if and only if its image is nonzero at some maximal prime power dividing $m$. The full prime power matters. For example, 6 vanishes modulo both 2 and 3, but survives modulo 4 and modulo 12. For $m=1$ the set of prime factors and the entire support are both empty.

Choose a prime factor $q$ of $m$. Suppose one has proved that each other primary component $p$ has no supported index at or above a specified cutoff $C_p$. Enumerate each such component below its own cutoff and take the union $E$. The support modulo $m$ is the union of $E$ and the support of the $q$-primary component. Consequently a target $T$ equals the composite support exactly when $T$ contains every index of $E$ and agrees with the active component off $E$. If all components have cutoffs, finite enumeration gives the entire support.

| Module | Checked contribution |
| --- | --- |
| [MixedCRT](lean/MixedCRT.lean) | Primary reduction on actual series coefficients, finite exceptions, the target criterion and the case with every component bounded. |
| [FiniteExceptionDFA](lean/FiniteExceptionDFA.lean) | An explicit finite automaton recognizes $E$ on little-endian base-$q$ digits. A state stores the possible residual quotients of members of $E$. Union with the active automaton recognizes the complete support. |
| [BoundedDFAComparison](lean/BoundedDFAComparison.lean) | Any disagreement between two finite automata has a word shorter than the product of their state counts. An executable search returns a distinguishing word or certifies equivalence. |
| [ReachableStateBound](lean/ReachableStateBound.lean) | The strict bound can be sharpened to the number of reachable state pairs, including when ambient state spaces are infinite and the reachable product is finite. |
| [CanonicalMixedDecision](lean/CanonicalMixedDecision.lean) | After intersecting each automaton with the canonical-word language, the executable returns no distinguishing word exactly when the actual composite coefficients have the requested support on the encoded domain. |

The last theorem takes proofs that the local tests represent the actual reduced coefficients, the foreign cutoffs hold, the digit encoding covers the stated domain and the active and target automata are correct on canonical words. If the canonical language encodes only positive integers, degree zero requires a separate check. The finite-exception automaton handles padded representations as well. Applying the theorem to a particular series requires separate proofs of those hypotheses.

The implementation enumerates words up to the bound from the total state counts. The sharper reachable-state bound is a theorem. Even the exception automaton permits up to $2^{1+\max E}$ states for nonempty $E$, so exhaustive comparison can cost substantially more than reachable-pair graph traversal.

## Reproduce

Use Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. Build the imports and execute the verifier from the root of a Lake project with the pinned mathlib environment. Replace the path to this directory in the last line.

```sh
lake build Mathlib.Computability.DFA Mathlib.Data.Fintype.Powerset Mathlib.SetTheory.Cardinal.Finite Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.ZMod.Basic Mathlib.RingTheory.PowerSeries.Basic
lake env python3 /path/to/mixed-support/verify.py
```

The verifier builds all five local modules in an empty temporary directory. It scans for unproved placeholders, enumerates the transitive axioms of every project theorem, exercises the arithmetic and finite-exception examples and runs Lean's independent kernel checker on each compiled module. The standard axiom allowlist consists of propositional extensionality, classical choice and quotient soundness. [Recorded replay](verification/replay.txt) · [Executable examples](verification/Smoke.lean)

The primary reduction uses mathlib's maximal prime-power divisibility criterion. The finite-state shortening argument uses mathlib's splitting theorem for long computations. [Natural-number factorization](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Factorization/Basic.lean) · [Deterministic finite automata](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Computability/DFA.lean)
