# RULE30-010 — Deficit paths and their surviving tiles

David Boyd (GitHub Bropdrop) directed the research. OpenAI Codex derived and formalized the results and performed the verification. The complete prize theorem remains open.

## A path pairing that respects the gates

Use right depth $h$ and the frozen pair of actual singleton histories at ages $t$ and $t+q$. A path from input depth $a>u$ chooses moves $0,1,2$. From depth $x$ at tick $s$ their respective gate values are
$$1,\qquad 1+R_{x-1}(s),\qquad 1+R_{x+1}(s+q).$$
Here $u\ge1$ is the discarded right band and addition is over the binary field. A word contributes if every chosen gate equals one. The product of its gates is then one. Decomposing by the final move gives exactly the three terms in the established packet-weight recurrence. Lean proves that $W_a(t,h)$ is the parity of this list of enabled words. At the source observation $t=2p+2+2m$, $h=4p+2$, the complete family consists of words of length $t$ with $2n_0+n_1=4m+2+a$, filtered by those gates. Equivalently one chooses disjoint positions for stays and one-depth moves, and makes two-depth moves everywhere else. Each such choice has the required endpoint. Positions affect which gates it encounters.

Partition the times into aligned two-tick tiles. Keep the intermediate endpoints at the tile boundaries fixed. In each tile list the enabled two-move realizations of its displacement in lexicographic order. Pair indices $(0,1),(2,3),\ldots$ within this list. In a whole path, change its first tile with a paired index to its mate. If none exists, leave it fixed. An odd final single tick may be held unchanged.

Changing a tile preserves all tile endpoints, so the very same local lists and the same first paired tile are found on the return trip. This is a weight-preserving involution. Every fixed path uses the last realization of an odd-sized list in **every** tile. For each coarse path with this property there is exactly one fixed fine path. Thus an odd coarse transition can replace all its fine alternatives, with no assumption that swapping two arbitrary moves preserves their gates. This construction iterates on aligned dyadic blocks: split each block in half, sum the products of the two subblock parities over the possible middle depths, and keep exactly the odd resulting transitions. Binary decomposition of the total duration handles arbitrary lengths. The number of surviving coarse paths can still exceed one, and multiple coarse paths can cancel.

## Two structural constraints on survivors

A two-tick tile starting at depth $x\ge3$ with displacement one has alternatives $01$ and $10$. Its parity is
$$
(1+R_{x-1}(s))+(1+R_{x-1}(s+1))
=R_{x-2}(s)\lor R_{x-3}(s).
$$
The later history disappears from this coefficient. There is exactly one enabled ordering if and only if the indicated upstream pair contains black. This invalidates unconditional geometric swapping at **arbitrarily large depths** on the singleton itself: take $x=2k+1$ and $s=k-1$ for $k\ge1$. Right depth $2k$ is outside the early cone at age $k-1$ and is the black left edge at age $k$. The two orders therefore have opposite gate values. Choose $u<x\le 2q$ if a packet coordinate is required. This concerns a local tile inside the transport rule, not necessarily a full surviving source path.

For displacement two the alternatives are $02,11,20$. The stay/two-move alternatives have combined parity $R_x(s+q)\lor R_{x-1}(s+q)$ by the same update on the later row. The remaining product is $(1+R_{x-1}(s))(1+R_x(s+1))$. Their XOR is the exact coarse coefficient. In particular, even an enabled $11$ path can disappear by pairing with another enabled alternative. Pure stays and two successive maximal moves each have only one geometric realization. [Lean proofs](Deficit.lean)

## Fixed endpoints and varying endpoints

The previous [barrier study](../rule30-009-barriers/README.md) supplied a paper proof that sufficiently distant dyadic references have identical masks for fixed earlier endpoints. RULE30-010 now proves **the full coefficientwise stabilization statement in Lean** by an independent triangular recurrence.

Fix $q,u,a$ with $a\le2q$. Write $Z_k(t)=W_a(t,2(q+t)+2-k)$, using natural subtraction. The first two padded indices $k=0,1$ vanish by the speed bound. For each fixed $j$, at all sufficiently late ticks,
$$
Z_{j+2}(t+1)=Z_j(t)+(1+U_{j-2q}(t))Z_{j+1}(t)
 +(1+U_{j-1}(t+q))Z_{j+2}(t),
$$
where $U_i(t)=u(t,i-t)$ is a fixed left diagonal, identically white at negative offsets. The right cutoff and natural subtraction have no effect at these late ticks. Each coefficient stream has an eventual power-of-two period. By induction the first two input streams share such a period with both coefficients. The last coordinate is a two-state transducer driven by those streams, so it eventually has a power-of-two period too. This proves `west_clock`.

At the desired observation $k=2q+4m+4$ is independent of $p$. For $p=C+2^b$, sufficiently late observation ages coincide modulo the settled clock. Taking a common threshold for the finitely many inputs $a\le2q$ proves `stable_mask`: every pair of later references agrees on the entire packet. The earlier paper's sharper block-rank calculation remains separately identified as a paper result. The new proof uses no such rank formula.

There is a useful limit recurrence when varying the earlier endpoints. Fix the lag $q$ and the progression $p=C+2^b$. With $t_m=2p+2+2m$, $H=4p+2$, let $S_{m,r}$ denote the stationary mask for the readout at $(t_m,H-r)$, for fixed $r\ge0$. The proof of `west_clock` applies at $k=2q+4m+4+r$, so each of these limits exists coefficientwise. Advancing $m$ by one advances the time by two at the same right depth. Consequently
$$S_{m+1,r}=\sum_{d=0}^4 B_{m,r,d}\,S_{m,r+d}.$$
Here $B_{m,r,d}$ is the stationary two-tick tile parity from depth $H-r-d$ to $H-r$. Its limit exists because its finitely many gates lie on fixed left diagonals, sampled at ages with a common late dyadic phase. For $d=1$ this coefficient is the upstream OR derived above. For $d=2$ it is the explicit three-alternative parity. This is a paper consequence of the kernel-checked stability and tile identities. It varies the earlier endpoint, can be iterated across larger gaps, and makes explicit the four off-ray masks still needed. It does not force their XOR at the exponent steps in the prize criterion.

## Sparse extraction and adversarial checks

For masks already in the common eight-offset band, record two bits: the protected offset-eight coefficient and the actual common packet readout. Both are linear under XOR when the observations have been aligned to the same packet and epoch. The earlier six-pull test removes the high offsets exactly when the first bit is zero. If any finite combination has signature $(0,1)$ then either a single mask already has that signature, or a pair has signatures $(1,0)$ and $(1,1)$. Conversely either case works. The Lean result `short_extraction` proves the necessity for lists of arbitrary size. Thus extra masks bring no independent higher-order possibility once the comparison has been reduced to **these two bits**. Overlap parity must still be checked, and this criterion does not guarantee a suitable pair.

For additive Rule 150 the tile gates are constant. The generating polynomial for displacements is $1+X+X^2$ and at $2^b$ ticks only the displacements $0,2^b,2^{b+1}$ survive. Its center is nevertheless always black: reflection pairs unequal centered step sequences by negating each signed step, and only the all-zero sequence is fixed. Rule 102 has displacement polynomial $X+X^2$; all one-depth moves give its unique center path. Thus even arbitrarily large dyadic cancellations and sparse survivors can coexist with periodic centers. The singleton counterexamples that defeated naive propagation, parity and scaling are preserved in the predecessor archives. The replay includes the previous gate/source and moving-frame controls and the old sparse-scaling counterexample. The new independent control checks the involution, fixed-path parity and direct bitset evolution, with both additive rules as negative controls. [Controls](controls.py)

**Remaining obstacle.** The unpaired words have an exact characterization at every chosen tile size. No proof forces their combined readout to differ from the overlap for each arbitrary onset and exponent period. The off-ray columns in the varying-endpoint recurrence are still free to cancel. In particular, the proved involution supplies neither universal entry into the eight-offset band nor signatures yielding a mismatch in every required progression. The conditional prize composition in RULE30-009 therefore remains conditional.

## Preservation and replay

The branch begins at the unchanged public PR #13 head `5a15b3f61629d77f124066132742fbd6e2adefae`. Before research, the preceding public bundle and evidence ZIP were retrieved anonymously, checked against SHA-256 and restored, the historical study manifests were verified in both restorations, and the release checksums were verified locally. The prior 851-declaration verification logs, manuscripts and complete reachable source history are preserved. [Baseline receipt](evidence/public-retrieval.json) · [Previous dossier](../rule30-009-collective/DOSSIER.md)

Run `bash studies/rule30-010/replay.sh /path/to/Rule30PrizeKit` with the pinned kit and Lean 4.35.0. The script verifies the parent assembly hash, compiles the cumulative module, invokes the official partial checker, replays it in the standalone kernel, audits its transitive axioms, reproduces the dependency index and runs the controls. The separate checkout replay is on the same host. The proof of survival by canonical representatives is given above; Lean checks the path-count recurrence, index pairing, tile involution, and listed local gate identities. No historical priority is asserted for path expansion, involution pairing or transfer-matrix multiplication. [Verification metadata](evidence/provenance.json) · [Primary log](evidence/replay-primary.log) · [Independent log](evidence/replay-independent.log)
