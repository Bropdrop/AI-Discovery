# RULE30-020 · What the next two western bonds reveal

For any fixed column $x$ of the Rule 30 singleton, if its trace is eventually periodic, at least one of the two source streams $Q_{x-2}$ and $Q_{x-3}$ is nonperiodic. This statement covers arbitrary periods and transients, including unrelated proposed periods for the two bonds. It restricts a recursive elimination based on proving each bond periodic. It does not exclude cancellation between their filtered contributions. [Lean proof](Bonds.lean)

## Reconstructing the neighboring column with one bit of memory

Let $c_t=u_x(t)$, $l_t=u_{x-1}(t)$ and $k_t=u_{x-2}(t)$. The Rule 30 update gives $Q_{i-1}(t)=u_i(t)(1-u_i(t+1))$. Thus $N_t=Q_{x-2}(t)$ detects a fall in $l$, and $D_t=Q_{x-3}(t)$ detects a fall in $k$. The next left bit is determined exactly:

| Current state | $l_{t+1}$ |
|---|---|
| $l_t=1$ | $1-N_t$ |
| $l_t=0$ and $c_t=1$ | $1-c_{t+2}$ |
| $l_t=c_t=0$ | $D_t\lor N_{t+1}$ |

In the second case the center stays black for the next tick, so its subsequent value is the complement of $l_{t+1}$. In the third case $l_{t+1}=k_t$. If $k_t=0$, both detectors give zero. If $k_t=1$, then $l_{t+2}=1-k_{t+1}$; the two detectors read $1-k_{t+1}$ and $k_{t+1}$, respectively. This proves the decoder under the actual nonlinear update.

If the center and both bond streams were eventually periodic, take a common period after a common onset. The decoder then updates one bit with a periodic input. Over a whole period the update on that bit is a constant, the identity or a flip, so the output is eventually periodic with period dividing twice the common period. Jen's theorem forbids two different singleton columns from both being eventually periodic. [Official Jen theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30Jen.lean)

## The part of the next bond that can be eliminated

Write $w_t=(1-c_t)u_{x+1}(t)$ and $d=c_{t+1}$, $e=c_{t+2}$, $c=c_t$. Over the binary field the exact next-bond split is
$$
Q_{x-2}(t)=(1-c)de+c(1-d)(1-e)+e w_t+c w_{t+1}.
$$
The first two terms depend only on three center readings. The remaining two use the eastern bit sampled at a white center. The identity follows by substitution in the fall formula and is kernel-checked in `next_bond`.

For $x=0$ and a cutoff $B\ge3$ in a proposed period-$P$ tail, the center-only part is removed by the RULE30-019 filter when $B+P\le q+1$. Here is the support adjustment to the [previous startup proof](../rule30-019-aggregate/README.md). A period of forcing at site $-2$ leaves a startup packet within radius $P+1$. At the first filter sample it has advanced $q+1-P-B$ ticks and lies within radius $q+2-B<q$. Dyadic sampling therefore retains only its center bit, which is constant under subsequent coarse additive evolution and disappears under the final temporal difference. This filter consequence is a paper deduction. The local split, decoder, periodicity obstruction and control are Lean theorems.

## Why the center alone needs an extra singleton argument

Two genuine spatially seven-periodic Rule 30 histories have the identical complete center trace $0110$ repeated forever. With bit zero at the center and increasing bit indices to the east, their four cyclic rows as integers are $(2,7,73,126)$ and $(112,25,111,32)$. Their $Q_{-2}$ bits differ at phase zero, and their $Q_0$ bits differ at phase one. Lean checks all sites and phases, including wraparound. Tiling the ring gives histories on the infinite line. These controls have infinite periodic initial configurations. They rule out a universal center-only formula for those bonds over general Rule 30 histories. Singleton-specific information could still restrict the joint signal.

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex developed and formalized this result. Reproduce with `bash replay.sh /path/to/Rule30PrizeKit`. The study imports only the official kit and diagonal module. The prize theorem remains unresolved. [Verification logs](evidence/) · [SHA-256 manifest](SHA256SUMS)
