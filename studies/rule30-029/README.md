# RULE30-029 · Singleton rigidity

**At every age and every dyadic width of at least eight, the singleton supplies a pair of genuinely nonzero tile contributions that cancel.** A second result identifies exactly how much source information suffices to continue the calculation. Two successive complete bond rows and a right support bound determine every later bond and every masked dyadic response. The parity of the surviving interior relative to the seam remains open. [All-scale pair](TileEdge.lean) · [Bond decoder](Decoder.lean) · [Closed transfer](SnapshotTransfer.lean)

The starting commit is `25133046e1c84a4b56785e480fe7d03e43a173a4`, with Git tree `d3fc8831835306a3d70bc780ef5b93ccfcda9215`. RULE30-028 used a width $d$, restart age $A=18+d$, and bond $Q_t(x)=u_t(x)u_t(x+1)$. Its two-bit coefficient reads sources inside the central forward cone $|x|\le t-A$ and the observation's backward cone. Write $I_d$ for this core readout and $S_d$ for the seam in the previously verified identity $J_d=1\oplus S_d\oplus I_d$. All sums below are over the two-element field. [Baseline and earlier counterexamples](../rule30-028/README.md) · [Required progression](../rule30-026/Qualified.lean)

## Which tile contributions really cancel?

The coefficient at a site is a pair $(a,b)$. The finer pair depends on the parity of the depth index and the elapsed time, in that order.

| Child | New coefficient pair |
|---|---|
| even, even | $(a,a+b)$ |
| even, odd | $(a,0)$ |
| odd, even | $(a+b,b)$ |
| odd, odd | $(0,b)$ |

A tile stores two readouts, one for each possible input basis vector. Pair a coefficient with these readouts by the ordinary dot product. Moving a child transition to the other side of the dot product transposes its two-by-two matrix. Adding the four transposed child summaries therefore computes the exact parent summary at any scale. A genuine leaf at $(t,x)$ carries $(Q_t(x),0)$. [Coefficient table](../rule30-028/Sieve.lean) · [Transpose and exact weighted sum](TileTransfer.lean)

Write $p=2^r$ and orient the tile towards increasing physical positions, starting at age $T$ and position $b$. On a temporal column let $E$ advance one tick, $U_p=1+E+\cdots+E^{p-1}$, and $V_1=0,\ V_{2p}=1+(1+E^p)V_p$. Write $u_x$ for the column at $x$, with filtered columns evaluated at $T$. The two readouts of the tile are
$$
\begin{aligned}
a(b)&=U_pu_{b-1}+V_pu_b+u_T(b)+u_{T+p}(b)+u_T(b+p),\\
b'(b)&=u_T(b)+U_pu_{b+p-1}+V_pu_{b+p}.
\end{aligned}
$$
Rule 30 gives the base case by writing the actual product $Q_t(x)$ as $u_{t+1}(x)+u_t(x-1)+u_t(x)+u_t(x+1)$. Substitution into the four transposed transitions proves the doubling step. Thus each tile uses only four spatial columns. For two adjoining tiles the shared filtered histories cancel exactly. The two facing readouts obey
$$
 b'(b)+a(b+p)=u_T(b)+u_T(b+p)+u_{T+p}(b+p)+u_T(b+2p).
$$
Both orientations are formalized. A tile whose two bottom corners are inside the restarted forward cone also satisfies the formula with the core mask in place. [Boundary proof](TileBoundary.lean) · [Mask hypothesis](TileCore.lean)

At the eastern edge take $b=T-h$, where $h<p$ and $h\le r$. The two distant cells at age $T$ are white by finite propagation. The other two are the same depth-$h$ right diagonal sampled $p$ ticks apart and agree by the verified diagonal clock. The facing readouts are equal. For $h=3$ each readout is **one** for every $T$ and $r\ge3$. To see the value, double a width $p$. The outer histories in its first half are white. The second half is the width-$p$ readout started $p$ ticks later, and the starting diagonal bit is preserved. This reduces the claim to width eight, where all eight possible phases are checked using the official packed-row semantics. At a restart $A=18+d$ with $p\le d$, the entire pair lies strictly outside the central forward cone. This locates an infinite family of actual cancellations and explains why those cancellations alone give no interior parity value. [Proof and domain of the pair](TileEdge.lean)

There are also interior constraints. At width two, both readouts being one requires a row word beginning with 110 in one orientation, or the word 1011 in the other. The corresponding words prohibit adjacent tiles from both having both readouts one. At width four the singleton itself violates that extension, at age 16 with anchors 12 and 8. Width-two tiles with both readouts one can occur arbitrarily late and deep in a restarted forward cone. Their ages can exceed the observation horizon for a specified qualifying width. [Local classification](TileLocal.lean) · [Width-four counterexample](TileRepeat.lean) · [Interior occurrences](TileInterior.lean)

## A closed recurrence using genuine emissions

Suppose the current row is white to the right of a known bound $R$. Let $q=Q_t,\ q'=Q_{t+1}$. Scan from $R$ towards the west, starting with $(v,w)=(0,0)$. At position $x$, the state stores the already recovered $(u_t(x+1),u_t(x+2))$. The recovered bit is
$$
 u_t(x)=
 \begin{cases}
 q(x) & v=1,\\
 1+q'(x+1) & v=0,\ w=1,\\
 q(x-1)+q'(x) & v=w=0.
 \end{cases}
$$
The new state is $(u_t(x),v)$. In the middle case the next two cells forming $q'(x+1)$ are $1+u_t(x)$ and 1. In the last case put $a=u_t(x),\ l=u_t(x-1)$. Then $q(x-1)=la$ and $q'(x)=(l+a)a=la+a$. This uses the actual nonlinear update. By induction the scan recovers every cell. Evolving the decoded row twice gives the next bond row. Consequently the packet $P=(R,q,q')$ advances exactly to $F(P)=(R+1,q',Q_{t+2})$. The scan has four internal states. The packet contains two full spatial fields. [Decoder, injectivity and iteration](Decoder.lean)

For a chosen Boolean mask $m(t,x)$, let $H_0(P,t,x)=m(t,x)q(x)$. A dyadic block of twice the size is given by
$$
 H_{r+1}(P,t,x)=H_r(F^pP,t+p,x)+H_r(P,t,x)+H_r(P,t,x-p)+H_r(P,t,x+p),\qquad p=2^r .
$$
The previously proved dyadic response identity supplies these four terms. The decoder proves that the later packet in the first term is the unique actual successor of the same starting packet. The formal result covers any further coarse width factor, the restarted cone mask, and the specific initial packet $(0,0,\mathbf1_{\{-1,0\}})$ of the centered singleton. Thus the recurrence computes genuine masked parity from time zero without any free future emission. [Dyadic transfer and initialization](SnapshotTransfer.lean)

Spatial range matters here. At every odd singleton age $A$ and every finite radius, a finite time-zero seed has identical bond observations at ages $A,A+1$ throughout that radius around $x=A$, yet has the opposite bond at $(A+2,A)$. This rules out a universal fixed-radius decoder on finite seeds even when one input is the actual singleton. [Equal-age counterexample](Latency.lean)

## Which source histories identify the singleton?

For a nonempty finite seed with initial extremes $l,r$, the leftmost bond of $Q_{t+1}$ is $l-t-1$. Define a second observed field $M_t(x)=Q_t(x-1)\lor Q_{t+1}(x)$. Its rightmost one is $r+t$. Indeed, at the current eastern boundary the two candidate bond bits are complementary. On the western side the next two boundary cells are both black. The two observed extrema therefore characterize a singleton at the origin exactly when they are $-t-1$ and $t$. They use complete spatial bond rows. [Hull and converse](LineageHull.lean)

The canonical finite-seed counterexamples from RULE30-028 each require at least two initial black cells whenever $d\ge30$. More generally, imposing the sparse restart profile out to radius $d+2Ak$ forces at least $k+1$ distinct ancestral black cells. The proof uses disjoint ancestral annuli and the forced western pair. Rule 150 already fails the western pair test at age two. A related block argument transports a nonzero reflected difference across nested selected blocks. Its observation site is selected by the argument and need not be the center. [Ancestral guards](Ancestry.lean) · [Budget bound](AncestryBudget.lean) · [Western pair and Rule 150](AncestryOrder.lean) · [Block transport](LineageBlocks.lean)

## Aligning actual cones across qualifying widths

For every divisibility step $K>0$, factor $K=2^v u$ with $u$ odd and take $L=\varphi(u)$. For arbitrary $r$ and $0\le i<j$, set $p_i=2^{v+r+iL}$, $m_i=2^{(j-i)L}-1$ and $d_i=3p_i m_i$. Each $d_i$ is a multiple of $K$ and exceeds any fixed bound once $r$ is large enough. Its third translated central cone has coefficient one and ends at the common physical age $18+3\cdot2^{v+r+jL}$. In the XOR of two of these cone readouts, the remaining late part can be written using just diagonal and endpoint cells. An earlier prefix of genuine sources remains. The exact comparison accounts for the different cone masks at the later start. [Construction and comparison identity](Active.lean)

Three widths give a simultaneous test. At $K=256$, outer widths 5376, 4608 and 3072 yield local widths 256, 512 and 1024, all ending at age 6162. All three local coefficients are one and **all three genuine cone parities are zero**. The independent controls at outer widths 512 and 1280 also remain in the replay. In the order $(S_d,I_d,J_d)$, their values are $(1,0,0)$ and $(0,0,1)$. [Three-cone certificate](ActiveControl.lean) · [Independent full-width source calculation](controls.py) · [Earlier width controls](../rule30-027/ControlCore.lean)

## Remaining mathematical obligation and reproduction

For each candidate period $P>0$, the baseline supplies a qualifying divisor $K(P)>0$. A periodic tail starting at $T$ would force $I_d=S_d$ for every qualifying multiple $d\ge256$ with $18+d\ge T$. What remains is an independent proof that for **each** such $P,T$, at least one of these widths has $I_d\ne S_d$ on the actual singleton. The decoder fixes the input to the transfer, and the edge theorem fixes specific cancellations. Neither fixes the XOR of the entire interior and seam. Asymptotically zero density is compatible with both parity values. [Quantifiers](../rule30-026/Qualified.lean) · [Isolated source control](../rule30-026/Region.lean)

David Boyd (Bropdrop) directed the research. OpenAI Codex developed the RULE30-029 proofs and computational checks. Run `bash replay.sh /path/to/Rule30PrizeKit` here with either official kit revision listed in `prepare.sh` and its pinned Lean 4.35.0. The recorded runs use separate kit checkouts on the same host. The script reconstructs the baseline assembly, checks source hashes, runs the official partial-claim checker and standalone kernel replay, audits transitive axioms, and executes the regressions. The prize target remains open. [Evidence](evidence/) · [Manifest](SHA256SUMS)
