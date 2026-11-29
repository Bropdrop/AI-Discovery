# RULE30-033 · Eastern words at a fixed center phase

Suppose the center of the actual singleton has period $P>0$ from time $N$. Among all binary words of width $W$, the fraction that occur arbitrarily late on sites 1 through $W$ at times $N+nP$ tends to zero as $W$ grows. A sparse set can still contain the two distinct recurrent words required by RULE30-032. The complete prize problem remains open. [Singleton theorem](SingletonDensity.lean) · [Starting result](../rule30-032/README.md)

## How the counting bound works

Prescribe the previous $h$ center bits. Write the final eastern word as an $h$-bit prefix followed by $k$ blocks of length $3h+2$, and set $A=2^{3h+2}$. An alternating block in a designated phase pins enough parent bits under Rule 30's left-permutive backward step to recover the near-center triangle from the center history. For each suffix containing this marker, at most one prefix is possible. There are exactly $(A-1)^k$ suffixes with no designated marker. Every suffix admits at least one prefix under some genuine Rule 30 initial configuration. The number of realizable words therefore lies between $A^k$ and $A^k+(2^h-1)(A-1)^k$. For fixed $h$, division by $2^h A^k$ gives limiting fraction $2^{-h}$. [Ancestral marker](MultiReset.lean) · [Triangle reconstruction](PhaseTriangle.lean) · [Realization and counting](Admitted.lean) · [Quantitative estimates](MeasureBound.lean)

For the actual singleton, every cofinally sampled word has a realization with the same preceding $h$-tick center history under the periodicity hypothesis. Unused bits at intermediate widths contribute at most a factor $2^r$ for $r$ extra sites. Taking $h$ sufficiently large then bounds the fraction by any positive reciprocal, eventually at every width. This counts distinct words. The theorem assigns no temporal frequencies to them. [All-width proof](SingletonDensity.lean)

## Which coupled tests survive

A candidate consists of two distinct $4P$-bit eastern words with a common $2P$-bit prefix containing a black cell. Each member of a passing pair must have a genuine finite cone realizing the entire *same* center clock through the terminal observation. At $P=3$, two backward steps exclude the pair of twelve-bit integers 321 and 385 (least significant site first). Separate predecessor-coordinate tests would miss the incompatibility. [Finite cone and explicit exclusion](Coupled.lean)

* For every positive $P$ and every prescribed $P$-bit clock, two finite seeds realize some candidate through depth $2P-1$. The seeds can both be chosen to stay outside every translated singleton orbit. [Finite-horizon construction](FiniteHorizon.lean) · [Seed criterion](SeedInvariant.lean)
* At arbitrary horizon $H$, either phase of the alternating two-tick clock admits a candidate. A white clock admits a single candidate passing every finite depth for each $P>0$. The alternating examples use complete spatially periodic worlds. Compactness identifies passing unbounded depths with a pair of complete histories under a common periodic clock, allowing infinite initial support. [Alternating histories](ClockBranches.lean) · [White-clock construction](MovingEdge.lean) · [Compactness theorem](ConeLimit.lean)
* There is a nonconstant Rule 30 background with center of least period 36. One diagonal stays white and supplies an open gate each tick. Flipping a bit on its eastern approach sends a discrepancy west at speed one. Its starting location can be chosen so that at time $H$ the discrepancy first reaches a site between $2P+1$ and $4P$; the common prefix still has a black site. Thus for every positive multiple $P$ of 36 and every $H$, a candidate passes at depth $H$ with this clock. The construction can choose the pair as a function of $H$. [Exact background and clock](RayEther.lean) · [Propagation and steering](Incoming.lean)

## Singleton ancestry and controls

For a finite nonempty seed, equality with a translated singleton row after $h$ ticks forces the original seed to have been the corresponding singleton row $h$ ticks earlier. The outer black edges fix the candidate time and location. A rightmost discrepancy then survives on its exact leading diagonal. Nevertheless a finite seed outside the entire translated singleton orbit can realize any prescribed finite spacetime window. It can even agree forever with arbitrarily wide moving collars of both edges of a sufficiently old singleton while retaining a discrepancy on an interior moving ray. These controls specify why a finite window and finite edge collars cannot certify singleton ancestry. [Global orbit test](SeedInvariant.lean) · [Collar construction](Collars.lean)

Rule 30 imposes a constraint between two rows of eastern agreements. Complementing all three inputs of its local rule changes the output by the XOR of the center and right inputs. A full shell of disagreements on two consecutive ticks would force an alternating patch and contradict an earlier center agreement. Rule 150 admits finite controls with a permanently shared black center and opposite values throughout such shells. It can also realize any prescribed finite center history and terminal eastern word. [Nonlinear shell law](BondConstraint.lean) · [Rule 150 shells](BondControl.lean) · [Rule 150 realization](LinearFree.lean)

The unresolved step is to exclude both co-recurrent words using a property of the actual singleton at arbitrarily late anchored times, or to derive an independent contradiction. Zero relative cardinality and failure of a candidate in one phase leave this step open.

## Provenance and verification

David Boyd (GitHub Bropdrop) directed this research. OpenAI Codex derived and formalized the study and ran the verification. The nonlinear reset language and the earlier finite ancestry and phase results are attributed in RULE30-032. The proof uses Wolfram's official Rule 30 definitions, its left-permutive realization results and mathlib compactness. This record makes no historical priority claim. [Baseline and attributions](../rule30-032/README.md) · [Official kit](https://github.com/WolframInstitute/Rule30PrizeKit) · [Prize problem](https://rule30prize.org/)

Two local checkouts of the official kit independently accepted all 62 partial theorem headlines using Lean 4.35.0. Both standalone kernel replays and transitive audits passed for all 613 local declarations. The only transitive axioms were propext, Classical.choice and Quot.sound. The set of verified official prize targets is empty. No prize submission was made. [Qualification record](evidence/qualification.log) · [Public baseline verification](evidence/baseline-public.log)

From the study directory, use a checkout at official kit revision 6289b3b984d26df4885564eced98164cad388bd2 or 5fb591588cfa869bfdc47946799b5ddd70a903d1 with its pinned Lake dependencies available.

```sh
sha256sum -c SHA256SUMS
bash replay.sh /absolute/path/to/Rule30PrizeKit
```
