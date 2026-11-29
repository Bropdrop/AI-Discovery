# A stationary-center telescope for arbitrary proposed periods

For every proposed center period $P>0$, one can choose a positive width step $K$ divisible by 256, depending only on $P$. If the actual singleton center has period $P$ from age $T$, then **at every positive multiple $d$ of $K$ with $18+d\ge T$, a specified parity of genuine nonlinear emissions from ages $18+d$ onward is odd**. The telescope reads the center at a fixed spatial site, even when $P$ has an odd factor. It uses no common period, settling-time bound, or independence assumption for the contributing bonds. The opposite parity for any qualifying width would rule out that period and transient. We have no proof forcing such a width for every proposal. [Composed Lean theorem](Obstruction.lean)

## How the interior linear contributions cancel

Work over the binary field. Write $E f(t)=f(t+1)$ and define temporal polynomials
$$
C_0=0,\qquad C_1=X+1,\qquad C_{j+2}=(X+1)C_{j+1}+C_j .
$$
Write $S$ for spatial translation. Since the additive part of Rule 30 is $L=S^{-1}+1+S$, the recurrence gives $C_d(L)=S^{-d}+S^d$. The two terms at the intermediate spatial distances occur twice and cancel. This polynomial identity has a version for the actual nonlinear evolution. Let $Q_t(x)=u_t(x)u_t(x+1)$ and define a parity $J_d(t,x)$ using only those true sources:
$$
\begin{aligned}
J_0(t,x)&=0,\
J_1(t,x)&=Q_t(x),\\
J_{j+2}(t,x)&=J_{j+1}(t+1,x)+J_{j+1}(t,x)+J_j(t,x)\\
&\quad +Q_t(x-j-1)+Q_t(x+j+1).
\end{aligned}
$$
Then
$$
C_d(E)u_\bullet(x)(t)=u_t(x-d)+u_t(x+d)+J_d(t,x).
$$
Indeed $Eu=Lu+Q$. Apply $E+1$ to the two endpoints of the preceding identity, add the identity one width earlier, and cancel the two duplicated inner endpoints. This leaves the two new outer endpoints and precisely the displayed source recurrence. All bonds in $J_d$ are evaluated at ages between $t$ and $t+d-1$. [Stationary telescope](Diamond.lean)

## Why one progression works for an arbitrary period

On the finite set of binary phase words of length $P$, let $X$ rotate the phases. The map on pairs $(a,b)\mapsto (b,(X+1)b+a)$ is invertible, with inverse $(r,s)\mapsto (s+(X+1)r,r)$. Let $s_P$ be the order of this permutation and take $K=256s_P$. After any multiple $d$ of $K$ the pair initialized at $(0,(X+1)f)$ returns to its initial state for every phase word $f$. Its first component is $C_d(X)f$, hence zero. Every temporal read is at the onset or later if the initial read is. No period of a nonlinear source was used. [Finite permutation proof](PeriodEcho.lean)

For every positive multiple $d$ of 256, the actual singleton at age $18+d$ has a black cell at $-d$ and a white cell at $+d$. This reuses the two 19-bit edge-strip certificates of RULE30-007. Their packed states at ages 274 and 530 agree on each side, and both strips evolve autonomously. The established phase calculation applies to every positive multiple of 256, including nondyadic widths. The replay includes the relevant proof from the earlier study and the four kernel-checked packed row computations. Substituting those endpoint values and the zero temporal readout in the stationary telescope gives $J_d(18+d,0)=1$. [Original strip calculation](../rule30-007/Rule30Submission.lean) · [All-multiples lemma](Pivot.lean)

## Testing whether the quadratic parity must be even

The controls compute the genuine row by Rule 30 and propagate a second field from zero using the actual quadratic emissions. For a polynomial $C_d(X)=\sum_j a_j X^j$, the source readout is the XOR of those second-field center values after the selected $j$ ticks. This follows by linearity and $C_d(L)=S^{-d}+S^d$. The computation of that readout does not subtract the known endpoint from the observed center parity.

| Width $d$ | Starting age | Temporal center parity | Genuine source parity |
|---:|---:|---:|---:|
| 256 | 274 | 0 | 1 |
| 512 | 530 | 1 | 0 |
| 1280 | 1298 | 0 | 1 |

The nondyadic control is informative. $C_5(X)=1+X+X^2+X^3+X^4+X^5$ and $C_{2j}=C_j^2$, the latter following from the two spatial endpoints or the recurrence. Thus $C_{1280}$ reads six ages spaced by 256. Every period-three word contributes each phase twice. The actual sources at this width do attain the odd parity required by concealment. The width-512 zero is a finite witness for the corresponding early readings. These three cases supply no asymptotic claim. [Reproducible controls](controls.py) · [Output](evidence/controls.log)

## Two obstructions to shortcuts

* The quadratic eastern bonds themselves have unbounded least eventual periods. At a diagonal losing a predecessor's lag $p$, antiperiodicity of the new diagonal flips its product with the predecessor exactly at the predecessor's black ticks. There are arbitrarily late such ticks. Taking the first diagonal failing a proposed lag, then using factorial multiples to cover a finite list of candidates, excludes every uniform individual-clock bound. This result concerns physical emissions before propagation. [Lean proof](Clock.lean)
* A spatial cut moving at most one site per tick can suppress its entire one-tick interface correction exactly when its new boundary begins a white pair in the preceding row, for the allocation of sources specified in the proof. In a bounded white run the two black endpoints move inward. A white-pair path cannot cross either wall at that speed. For the singleton, if the first pair is inside the occupied interval at age $t$ and the cut stays exact on updates $t$ through $t+n$, then $2n+3\le2t$. This forces a spatial correction and does not determine its parity in a future center readout. [Lean proof](WhiteCut.lean)

The remaining mathematical task on this route is to find, for each proposed period and transient, a sufficiently late annihilating width with even $J_d$, or a different identity incompatible with the odd law. Neither the unbounded source clocks nor the failure of a perpetually correction-free interior cut provides that last implication. The official prize target is unresolved.

David Boyd (GitHub Bropdrop) directed the research. OpenAI Codex derived and formalized the present results. The temporal polynomial recurrence is the classical second-order recurrence for Dickson polynomials of the first kind in characteristic two. The application uses the previous singleton edge certificate and the Wolfram kit's right-diagonal theorems. No historical priority claim is made. Reproduce with `bash replay.sh /path/to/Rule30PrizeKit` on one of the listed revisions. [Verification records](evidence/) · [SHA-256 manifest](SHA256SUMS)
