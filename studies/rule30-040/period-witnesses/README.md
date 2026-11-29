# Finding a disagreement at a prescribed Rule 30 lag

For the centered singleton let $c(t)$ be the cell at position zero after $t$ ticks. We seek $t\ge T$ with $c(t+P)\ne c(t)$ for a specified $P>0$. We obtained a bounded witness for a class of measured period words and a limitation on using a finite portion of the singleton ancestry to prove unbounded gaps between surviving lags. The universal witness remains open.

## One multiple suffices

Suppose $c(s+mP)\ne c(s)$ for $s\ge T$. The list $c(s),c(s+P),\ldots,c(s+mP)$ contains consecutive unequal entries. This finds a witness at the **specified** lag $P$, on the same progression. If every lag in $(L,L+P]$ has a witness whose earlier age is in $[T,B]$, take $m=\lfloor L/P\rfloor+1$. The earlier age of the resulting lag-$P$ witness is at most $B+L$. The witnesses for the different lags can occur at different ages. [Formal proof](LagTransfer.lean)

This gives an exact interpretation of unbounded lag separation. In a periodic tail the surviving lags include all positive multiples of $P$, so every interval of $P$ consecutive positive lags contains a survivor. To use ancestry one must prove a *whole interval* is excluded, or directly exclude a multiple of $P$. Widely separated rejected lags and widely separated pairs of surviving lags both occur in periodic examples.

## How much singleton ancestry the multiples can share

For **every** $T,P>0$ (also $T=0$), there is a genuine Rule 30 starting configuration $x$ whose center agrees at every multiple of $P$ after age $T$ and whose evolution agrees with the singleton throughout

$$j>n-(T+P) \quad\text{at every age }n\ge0.$$

In particular, at time zero the entire eastern half, the center and the first $T+P-1$ western sites agree with the original singleton. The far western initial cells are unrestricted. This construction makes no claim about their support or about whether $x$ differs from the singleton in an unresolved case. [Formal proof of `seed_collar_all_multiples`](WesternWitness.lean)

To construct $x$, prescribe the genuine center before $T$ and repeat the next $P$ genuine readings forever. The official realization theorem gives a configuration with exactly this trace and the same entire original eastern half. The first $T+P$ genuine readings determine the first $T+P-1$ western sites by left-permutivity. Equality then propagates throughout the stated half-plane by finite propagation. Thus access to the entire indicated region, even together with the nonlinear update, leaves a permanently periodic completion possible. A proof using the complete seed can additionally use its white initial cells at and beyond depth $T+P$. [Wolfram kit realization theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Realization.lean)

## A measured word can force its own lag to fail

Put $f(n)=c(T+(n\bmod P))$. For a warmup $H\ge0$, consider all white phases in $[H,H+P)$. Each must follow a run of $9j$ black readings in $f$, for some $j\ge1$ that may differ across phases. Write $u$ for the first white immediately after the chosen run. A white phase $v$ qualifies when $v-u<4j$ or every reading from $u$ through $v$ is white. Runs used by the test start at nonnegative offsets. If all white phases qualify, the exact lag $P$ has a witness with

$$T\le t\le 2T+2H+P.$$

Indeed, absence of a witness through that bound forces the measured center to follow $f$ for the comparison window. The kit's black-run theorem fixes $2j$ alternating eastern sites at $u$. A finite domain-of-dependence argument fixes the first eastern site at both compared ages when $v-u<4j$. The kit's white-run theorem handles the other case. At black center phases the mask $c\lor u(\cdot,1)$ is already one. At all white phases the two masks now agree. The finite form of Jen's argument reconstructs the western boundary at the later comparison age and gives contradictory values at that position. Taking $H=P$ permits runs that wrap in the cyclic word. [Proof](PhaseCover.lean) · [Black-run and shield theorems](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean) · [Finite reconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)

For example, any observed $P$-word that is a concatenation of blocks $1^{9j}v$ with $|v|\le4j$ qualifies at $H=0$. The first white of each block starts its protected interval. This gives $t\le2T+P$. An alternating word has no adjacent black cells and has a white phase, so it fails the test at every warmup. [Word criterion and control](Blocks.lean)

The genuine block at $T=1688$, $P=13$ starts with nine black readings. At ages 1688 and 1701 both center readings are black. At 1689 the center is black and at 1702 it is white. The first disagreement therefore has earlier age 1689. Reconstructing at age $T$ with the true east, the first wrong western site is exactly $-14$. Generally the depth at launch of the first disagreement at earlier age $w$ is $w+P-T$. [Kernel-checked example](Example.lean) · [Exact western depth](WesternWitness.lean)

## Unconditional restrictions and their scale

* For every onset $T$ and any two positive coprime lags $p,q$, one lag has a disagreement. With $A=\max(1,T)$, the earlier age is at most $2A+q-2$ for lag $p$, or $2A+p-2$ for lag $q$. The kit supplies both center colors in $[A,2A]$. An adjacent color change there and a finite common-period argument give the stated bounds.
* Using the kit's existing 16,384-tick fixture, in **any** 4,097 consecutive candidate lags, at most one can agree at every earlier age in $[8192,12319]$. To see this, take $q=p+h$ with $1\le h\le4096$. The fixture supplies $8192\le s\le8223$ with $c(s)\ne c(s+h)$. The shared comparison cell $c(s+q)=c(s+h+p)$ must differ from one of those two. The lags are unbounded. The earlier ages are fixed, so this conclusion supplies witnesses for onsets through 8192. Multiples of a period greater than 4096 can obey this spacing bound.

The common-period argument is elementary periodic-word arithmetic of Fine–Wilf type. The computed small-lag contrasts, nonlinear black shields, center run bounds, realization construction and finite form of Jen's argument come from the official kit. The finite phase cover, stated witness bounds and original-seed spacetime completion above are the refinements checked here. [Transfer proofs](LagTransfer.lean) · [Official numerical fixture](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5fb591588cfa869bfdc47946799b5ddd70a903d1/lean/Ruliology/CellularAutomata/Rule30Window.lean)

## Verification and provenance

Prepared by OpenAI Codex at David Boyd's request (GitHub Bropdrop). The prior preservation commit is `4821ac4c1a728f773d98c79b1e164792412da85b`. Lean 4.35.0 checked the identical assembled source in two separate checkout and replay directories on one host with a shared dependency cache. The official checker accepted the partial claim in each. Standalone kernel replay and the transitive axiom audit passed in both. The audit found only `propext`, `Classical.choice` and `Quot.sound`. The complete prize target was not proved or submitted. [Verifier-pin transcript](evidence/kit-5fb5915.log) · [Public-kit transcript](evidence/kit-c8d7315.log)

With Lean installed, run `./replay.sh /path/to/Rule30PrizeKit` from this directory using either exact kit revision in the transcripts. Run `sha256sum -c SHA256SUMS` for the evidence. `python3 witness.py 13 1688` independently reproduces the example using the kit's packed row update. Optional `--through B` searches only earlier ages through $B$ inclusive. A null result records agreement in that finite interval. [Example output](evidence/example.json)
