# RULE30-028 · Nested elimination with ordered boundaries

**The elimination recurses.** Every translated dyadic cone has a single coefficient in its parent. A zero deletes the entire cone for any contents. A one passes its local parity upward. The rule holds at arbitrary depth on the unchanged, centered singleton. The western black bit and eastern white bit are the same two physical cells at every level. Some branches survive every refinement. Their parity relative to the seam remains unresolved.

Start with the RULE30-027 baseline at `e42b932b1570475b3f641e278512f37957672251`. A width $d$ starts at age $A=18+d$. The bond source is $Q(t,x)=u_t(x)u_t(x+1)$. Elapsed time is $s$. The central cone uses $|x|\le s$ within the dependency region $|x|+s<d$. The previous response identity is $J_d=1\oplus S_d\oplus I_d$, where $I_d$ reads the cone and $S_d$ reads its inner boundary. [Baseline](../rule30-027/README.md) · [Baseline checksum replay](evidence/baseline-manifest.log)

## The recursive test and its first stopping point

Put $p=2^k$ and $d=pN$. A cone at coarse time $b$ and coarse site $c$ consists of the sites
$$
s=pb+u,\qquad 0\le u<p,\qquad |x-pc|\le u .
$$
After $k$ compressions, a source supported on this cone can contribute at only one coarse site, $(b,c)$. The other coarse time blocks are disjoint. At time $b$, a distinct coarse center is at least $p$ sites from $pc$, while the forward displacement from $pc$ and the backward displacement from that center sum to less than $p$. Thus the full response factors exactly as
$$
\text{weight of a unit pulse at }(b,c)\text{ at width }N
\quad\times\quad
\text{local width-}p\text{ response}.
$$
A terminal pulse can make the local factor one. Hence the coarse coefficient being zero is **necessary and sufficient** for erasure for every source supported on the cone. These are identities of the readout. All remaining genuine emissions retain the values they had in the actual evolution. [Factorization, sharpness and nested deletion](Translated.lean)

For each proposed period, first choose its qualifying step $K=2^v m$ with $m$ odd. For arbitrary $r\ge0$ take $p=2^{v+r}$ and $d=3mp=3K2^r$. These widths pass any finite transient and preserve the ordered pair. The first $p$ core ages drop out by RULE30-027. **Among the remaining ages a second cone drops out**, namely $p\le s<2p$ with $|x|\le s-p$. This deletes an inner triangle of those ages. The next central translated cone, $2p\le s<3p$ with $|x|\le s-2p$, has coefficient one for every odd $m$. Its emission parity cannot be removed by the same source-independent test. Other descendants can still be deleted. Taking the full power of two out of $K$ makes the stopping point apply on the qualifying widths themselves. The combined Lean theorem includes the ordered endpoint bits and the conditional equality to the seam on a periodic tail. [Joint theorem](SieveCore.lean)

## Four states suffice for the fine source weights

At radius $h=|x|<d$ and elapsed age $s$, write $n=d-h$. The pulse weight is $[X^s]F_n$, where $F_0=0$, $F_1=1$ and $F_{n+2}=(1+X)F_{n+1}+F_n$. Retain the pair $(a,b)=([X^s]F_n,[X^s]F_{n+1})$. In characteristic two the four finer coordinates have the following weights.

| Finer coordinate | New pair |
|---|---|
| $(2n,2s)$ | $(a,a+b)$ |
| $(2n,2s+1)$ | $(a,0)$ |
| $(2n+1,2s)$ | $(a+b,b)$ |
| $(2n+1,2s+1)$ | $(0,b)$ |

The identities $F_{2n}=(1+X)F_n^2$ and $F_{2n+1}=F_n^2+F_{n+1}^2$ give this table. A zero pair deletes the whole descendant square. A state with one live component has three live children, and $(1,1)$ has four children each with one live component. After two refinements at most 12 of the 16 descendants remain. After $2r$ refinements, **at most $12^r$ of the $16^r$ radius–age pairs in any aligned square** can remain. This upper bound even counts leaves whose first component is already zero. In the other direction, the pair at $(n,n)$ is always $(0,1)$. The last possible central bond of every positive width has coefficient one. [Transition table, tile cardinality and terminal coefficient](Sieve.lean)

Finite superposition turns the coefficient calculation into a theorem about deleting all corresponding genuine emissions at once. It also permits deletion after the prefix and second cone have already been removed. No independence between neighboring bonds is assumed. An independent implementation traverses the surviving branches and reads the singleton's genuine adjacent-black products. At both mandatory widths, 512 and 1280, it returns $I_d=0$ with boundary $(1,0)$. The inherited seam values are one and zero respectively. Those two widths test the dyadic sieve; neither is a multiple of three. [Superposition](Superpose.lean) · [Actual remaining source](SieveCore.lean) · [Direct controls](controls.py)

## What must travel with the ordered pair

At level $j$ sample $U_j(t,x)=u_{A+2^jt}(2^jx)$ and carry the effective forcing $F_j$ obtained from the actual $Q$. The pair of fields is closed under dyadic compression. $U_{j+1}(t,x)=U_j(2t,2x)$, and $F_{j+1}(t,x)$ is $F_j(2t+1,2x)$ plus the three adjacent $F_j$ values at time $2t$. The next $U_j$ row is its Rule 150 update plus $F_j$. At every level $j\le k$ of a width $2^kN$, the ordered endpoints in coarse coordinates are $\pm2^{k-j}N$. Both refer to the original row at $A$. Restricting to the central cone produces two correction streams, one on each moving boundary. Compressing those streams again keeps them on those boundaries. Their values telescope to actual diagonal samples and starting-row endpoints. This proves a recursion with a fixed number of boundary streams; the values on those streams still depend on the singleton history. [Ordered multiscale dynamics](Coupled.lean) · [Mask identity](MaskFlux.lean) · [Induction over all scales](MaskTower.lean) · [Physical boundary corrections](MaskJoined.lean) · [Telescoping proof](MaskPhysical.lean) · [Pure dyadic exterior](MaskApex.lean)

The singleton itself rules out restarting plain Rule 30 at half resolution. At every qualifying age, the even-site input at $x=d-2$ is $(0,1,0)$. The true two-tick output there is zero, whereas a fresh Rule 30 update would give one. At $x=d+4$ and $d+6$ even the same retained input $(1,1,1)$ has opposite true outputs. Consequently no homogeneous radius-one Boolean rule advances that entire retained row. [All-width singleton counterexample](CoarseControl.lean)

Two further controls distinguish causal information from a parity claim.

- In the true singleton restart row, flipping just the eastern endpoint survives one inward gate and is stopped by the second. Flipping the western endpoint reaches the center at tick $d$. Across all four endpoint interventions the seam changes by the western toggle alone, and every sampled core bond is unchanged. These interventions describe sensitivity in a fixed background. [Causal propagation](Order.lean) · [Exact response table](OrderSeam.lean)
- For every $d\ge3$, two genuine finite seeds can have the **same ordered** boundary $(1,0)$ and the same seam parity but opposite core parities at $A=18+d$. The proof uses four restart patterns. Their mixed XOR vanishes for all linear seam observations, while their first shared terminal bond has mixed XOR one. Left-permutivity lifts the required finite restart patches to finite-support initial configurations. The seeds depend on the width; the result makes no assertion that either seed is the centered singleton. [Finite-ancestor construction](CounterLift.lean) · [Nonlinear probes](CounterProbe.lean) · [Ordered counterexample](CounterOrdered.lean)

## Status and reproduction

An infinite family of smaller support bounds does not fix the XOR of the surviving terms. A solution by this route still requires a correlation in the actual singleton that forces a nonzero difference between that XOR and $S_d$ at one late qualifying width for every proposed period and transient. The inherited isolated depth-21 bond remains a counterexample to inference based on source-independent doubling alone. [Isolated-bond proof](../rule30-026/Region.lean)

David Boyd (Bropdrop) directed the research. OpenAI Codex developed the RULE30-028 proofs and controls using the official Wolfram kit and the separately preserved RULE30-025 through RULE30-027 results. Reproduce the study with `bash replay.sh /path/to/Rule30PrizeKit` in this directory on a kit revision listed in `prepare.sh`. The script rebuilds the pinned source assemblies, runs the official partial-claim checker, standalone kernel replay and transitive axiom audit, and executes the width regressions. The recorded checkouts are independent builds on the same host. [Evidence](evidence/) · [SHA-256 manifest](SHA256SUMS)
