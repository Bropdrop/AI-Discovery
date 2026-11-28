# Rule 30 in coordinates moving with the source ray

David Boyd (Bropdrop) directed the investigation. OpenAI Codex derived the refinements, implemented the proofs and tested the controls. This is a partial result on Wolfram Prize Problem 1. The complete singleton center nonperiodicity theorem remains open.

## The total parity has one suffix bit

Let $u(t,x)$ be singleton Rule 30 and write addition in the binary field. In the preceding study a ray of length $m$ was sampled at time $2m+2+2k$ and position $-2m+2k$. Let $A_m(k)$ denote this sample. One two-tick gate is the difference $A_m(k+1)+A_m(k)$. For a shorter ray $m$ and a longer ray $n$, take any cut $k\le m\le n$ at which the samples agree. The previous left-diagonal theorem supplies such cuts in the prescribed exponent family. Write $S$ for the sum of both post-cut gate parities. Define the right diagonal $R_h(t)=u(t,t-h)$ and its lag discrepancy $J_h^q(t)=R_h(t)+R_h(t+q)$. Then

$$
\boxed{S=\big[A_m(m)+A_n(m)\big]+J_{4n+2}^{\,2(n-m)}(2n+2+2m).}
$$

The bracket compares the two rays at the end of the overlap. The second term is a single right-diagonal bit. To prove the formula, telescope the gate differences on the common interval from $k$ to $m$. The cut terms cancel. On the extra interval from $m$ to $n$, the longer ray stays on right diagonal $4n+2$ and advances by $2(n-m)$ ticks. Its two boundary values give exactly $J$. In particular, local gate mismatches on every completed run of sample disagreement pair at the entry and exit. An open run contributes one bit. The longer ray can contribute a second copy of the same bit.

There is another exact placement for the endpoint term. Shift the longer comparison forward by $n-m$ two-tick samples. Its spatial positions now agree with the shorter ray at *every* tick, while the age difference is $4(n-m)$. Both sums from the cut to the aligned ends have length $m-k$. Their starting discrepancy $A_m(k)+A_n(k+n-m)$ replaces the old unmatched suffix. Telescoping all the way to both centers simply reads their original difference. The single residual above is necessary in the indicated overlap decomposition because it takes both values on the actual family. A claim of optimality across arbitrary representations would require a different argument. [Lean source](Refinement.lean)

## One recurrence follows the ray

Set $V_m(h,s)=u(2m+2+h,-2m+h+s)$, where $h$ counts individual ticks and $s$ is offset to the right of the moving observation. The original sample is $V_m(2k,0)$. Rule 30 gives

$$V_m(h+1,s)=V_m(h,s)+[V_m(h,s+1)\lor V_m(h,s+2)].$$

For two rays write $a_s=V_m(h,s)$, $b_s=V_n(h,s)$ and $e_s=a_s+b_s$. At the next tick,

$$e'_s=e_s+(1+a_{s+2})e_{s+1}+(1+b_{s+1})e_{s+2}.$$

Expanding OR as $x+y+xy$ proves the identity, including the term from changing both inputs. It absorbs the simultaneous change of time and left-diagonal depth. The coefficients depend on the two evolving rows. The singleton's rightmost discrepancy is always one at offset $4n+2$ when $m<n$, and every offset to its right is white. These data leave room for cancellation at offset zero.

## Where the suffix bit comes from

In right-depth coordinates the same triangular recurrence yields

$$
J_{h+2}^q(t+1)=J_{h+2}^q(t)
 +(1+R_h(t))J_{h+1}^q(t)
 +(1+R_{h+1}(t+q))J_h^q(t).
$$

The kit proves $R_h$ periodic from age zero with period $2^h$. Hence $J_h^q(t)=0$ at all ages for $h\le u$ if $2^u\mid q$. At age zero, singleton support also gives $J_h^q(0)=0$ for $h>2q$ and $J_{2q}^q(0)=1$ for $q>0$. For $u\ge1$, all input to a later residual therefore comes from a finite interval of the actual age-$q$ row. The exact readout is

$$
J_h^q(t)=\sum_{u<a\le2q} W_a(t,h)J_a^q(0).
$$

Start $W_a(0,h)$ at the Kronecker delta. At each positive time set its value to zero for $h\le u$ and use the displayed triangular recurrence everywhere else, with the actual coefficients. Linearity with those coefficients fixed proves the formula by induction. This removes the entire suffix sum of nonlinear gates and identifies exactly where its input may be nonzero. Computing the masks still requires information from the two actual histories. It supplies no unconditional sign or parity for the readout.

### Counterexamples using the singleton

Here $I,J,B$ are the original exponents. The center ages are $18+2^I+2^J$ and $18+2^I+2^B$.

| $(I,J,B)$ | Suffix lag $q$ | Short endpoint | Long ray at end of overlap | Long endpoint | Overlap bit | Suffix bit | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| $(8,8,10)$ | 384 | 0 | 0 | 1 | 0 | 1 | 1 |
| $(10,10,12)$ | 1536 | 0 | 1 | 0 | 1 | 1 | 0 |
| $(8,10,12)$ | 1536 | 1 | 1 | 1 | 0 | 0 | 0 |

The last two comparisons share the entire $q=1536$ initial packet, the same globally defined evolution of $J^{1536}$, and its black input at depth 3072. Different observation depths and ages give opposite readings. In the middle row a gate at index 324 differs, an open disagreement reaches the end of the overlap, and the suffix erases its contribution. The last row refutes compulsory nonzero residual even for an admissible even-gap singleton comparison. The first row retains a genuinely distinguishing example. The first two comparisons are the previous archived controls. The third tests the first off-diagonal choice on the same even progression. All endpoint bits have kernel proofs against the kit's packed-row theorem. An independent integer-bitset implementation evolves both full right-depth rows and the lag error and checks agreement at each tick. [Kernel proofs](Refinement.lean) · [Independent reproduction](frame_controls.py) · [Readings](evidence/frame-controls.json)

## Remaining prize obstacle

For every exponent onset $M$ and positive progression parameter $d$, one must still produce an aligned $I,J$ beyond the required onset, with $d\mid J-I$ and $B=J+2d$, for which the overlap bit differs from the packet readout. This would produce a strip mismatch and close the existing chain to the official prize theorem. Periodicity would permit equal bits in every required comparison on a sufficiently late exponent progression. The edge bit, finite packet support, doubled diagonal periods and frequency of local disagreements do not settle the parity of that scalar product at the required moving observations. The controls disprove pointwise boundary forcing. They leave the existential statement over each late progression open.

## Dependencies, verification and attribution

- The official kit supplies the definition of singleton Rule 30, its left and right edge values, exact diagonal recurrences, the short eventual left clock, reset and twin laws, the right-diagonal clock, and the packed-row equivalence. The previous study supplies two-tick transport, the cut and the conditional composition into Problem 1. [Prior study and literature](../rule30-009/README.md) · [Pinned Wolfram kit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/5fb591588cfa869bfdc47946799b5ddd70a903d1)
- The refined onset gives a larger certified region of agreement. The returned discrepancy and phase constraint apply at a fixed left depth. The moving-frame recurrence, endpoint splitting and packet formula apply along the actual source rays. The exact declaration-level graph lists the previous and current proofs and each direct local dependency. Imported results are cited at their point of use in the Lean source. No claim of historical priority is made for elementary telescoping, finite-state period minimization, characteristic coordinates or linear superposition. [Diagonal analysis](DIAGONALS.md) · [Dependency graph](evidence/dependencies.json) · [Consolidated dossier](../rule30-009/DOSSIER.md)
- Run `bash studies/rule30-009-refinement/replay.sh /path/to/Rule30PrizeKit` from a restored source tree. This checks the kit, Mathlib, compiler and prior assembled source identities. It builds from source, invokes the official checker in partial-claim mode, runs standalone kernel replay, audits the transitive axioms, compares dependency data, and reproduces the three controls above along with the preceding study's controls. The two primary replays used separate pinned checkouts and fresh submission build directories on the same host. The public ZIP verification follows from its own extraction. [Primary log](evidence/replay-primary.log) · [Separate checkout log](evidence/replay-independent.log) · [Reproducibility metadata](evidence/provenance.json)
