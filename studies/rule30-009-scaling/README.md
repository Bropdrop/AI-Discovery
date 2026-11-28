# Which part of the three-bit certificate scales?

David Boyd (Bropdrop) directed this investigation. OpenAI Codex developed the argument and verification. Wolfram Prize Problem 1 remains open.

## Algebraic reduction

Use the notation of the [collective residual study](../rule30-009-collective/README.md). Fix three lengths $m<n<p$, base lag $q=2(n-m)$, terminal depth $H=4p+2$, and $t=2p+2+2m$. When $2(p-n)=kq$, the two masks for $(m,p)$ and $(n,p)$ contain $k+1$ and $k$ successive blocks. Every block except the very first is identical, with the same depth, age and coefficients. Thus their sum at **each input coordinate** $a$ is just $W_a(t,H)$, the one-block observation mask. This cancellation uses no information about the packet values. It is formalized as `strip_mask_difference`.

For $(132,324,1092)$ this leaves the single observation at $(t,H)=(2450,4370)$. Its backward expansion is a sum of paths in the triangular recurrence. A term at depth $h$ carries to $h$ and can also contribute to $h-1$ if the early row is white at $h-2$, and to $h-2$ if the late row is white at $h-1$. Identical terms cancel in pairs. The band $h\le7$ is zero at every tick. At tick $s$, depths larger than $2(q+s)$ are unreachable from the packet because the depth increases by at most two per tick. They can be discarded. A reproducible set-based path calculation gives its first entry into the four-site western strip at tick 1116, at west offsets $1,3$. The checkpoint is a finite calculation. An analytic proof predicting entry into this strip from the exponents remains missing. [Independent checkpoint](checkpoint.py)

**The remaining 1116 steps have an algebraic solution.** Set $z_j(s)$ to an arbitrary propagated packet perturbation at west offset $j=2(q+s)-h$, taking negative offsets as zero. Within the first four sites, the early row is outside its light cone. The late row has $D_0=D_1=1$ and $D_2=0$ at these ages. These values follow from the moving diagonal update and $D_1(t)=1$ from age one. The four-coordinate map is therefore
$$
(z_0,z_1,z_2,z_3)\longmapsto (z_0,z_0,z_0+z_1,z_1+z_2+z_3).
$$
In the transpose, the mask $\{1,3\}$ becomes $\{0,1,2,3\}$ and then $\{0,2,3\}$. Subsequent pulls alternate between $\{2,3\}$ and $\{0,2,3\}$. Every even number of pulls of at least two gives $\{0,2,3\}$. Consequently the initial coefficients are exactly at depths $768,766,765$. This determines their support independently of the observed output parity. The four-bit cycle has a Lean proof. [Edge cycle](Edge.lean)

For **every even $q\ge10$**, the actual packet bits at depths $2q-3,2q-2,2q$ are $0,0,1$. At those positive depths the initial packet is the singleton age-$q$ row read from its west edge. The settled period-two clock reduces these three values to age ten. The theorem `edge_bits` proves odd parity whenever this particular support occurs. It supplies no guarantee that the mask reaches that support. [Formal results](Scaling.lean)

## Scaling and a single black bit

Here $I$ is the fixed first exponent. The three references are $J,J+2,J+4$ and all measurements use the singleton. The support size refers to the XOR of the two masks with the common longest reference, after restricting to the base packet.

| $I$ | $J$ | $q$ | Support size | Actual parity |
|---:|---:|---:|---:|---:|
| 8 | 8 | 384 | 3 | 1 |
| 8 | 9 | 768 | 12 | 1 |
| 9 | 9 | 768 | 181 | 1 |
| 8 | 10 | 1536 | 11 | 0 |
| 10 | 10 | 1536 | 12 | 1 |

Shifting the references alone by one changes the support to 12. Shifting all exponents by one gives 181. Even keeping the reference residue modulo two and holding $I=8$ fixed changes the parity to zero at the next step. Lean verifies the last assertion directly from the official singleton rows. All seven nonempty combinations of the three original edge masks were tested within each triangle. None isolates one coordinate there. [Computed masks and weights](controls.json) · [Reproduction](probe.py)

A **cross-scale** cancellation does isolate one predetermined black bit. At $I=8,J=9$ the west offsets are $\{0\}\cup S$ and at $I=8,J=10$ they are $S$, where
$$S=\{2,4,6,16,18,20,23,24,25,26,29\}.$$
Their lags are 768 and 1536. The packets initially live in different coordinate spaces. The equality of their corresponding west bits through depth 29 follows from `doubled_west` at $u=5$: both ages are on the same settled 32-tick phase through depth 30. Hence all eleven shared terms cancel **on the actual singleton**, leaving the black west boundary. This is an equality of the two readouts after identifying their proved common edge values. It gives a finite cross-scale isolation. It does not construct such pairs at arbitrary exponent onsets or ensure that a hypothetical period identifies all the required center endpoints.

## Qualification

The pinned Lean proofs cover the coefficient-level block cancellation, universal three-bit values, the two-cycle, the common west suffix and the scaled zero readout. The full numeric supports and entry checkpoint have reproducible finite Python calculations and a conventional derivation; their entire path expansion has not been formalized in Lean. The algebraic cycle provides a sufficient mechanism for arbitrary scales *if* the requisite entry mask and timing can be established. The failed scaling tests leave that uniform entry problem and the overlap-parity requirement open. No historical priority claim is made. Prior definitions, literature, and prize implications are in the [consolidated dossier](../rule30-009-collective/DOSSIER.md).

Run `bash replay.sh /path/to/pinned/Rule30PrizeKit` in this directory to reproduce the partial checker, standalone kernel, axiom audit and controls. The independent replay uses a separate pinned checkout on the same host.
