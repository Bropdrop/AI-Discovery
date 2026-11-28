# Which moving bond layers can carry the density obstruction?

Write $S_h(t)=Q_t(h-t)=D_h(t)D_{h+1}(t)$ for the actual singleton bond at depth $h$ from the expanding west edge. Take its emissions from absolute age $B$ onward, propagate them by the Rule 150 operator $L$, and read the center. The four-reading filter is $F_{q,P}$ from RULE30-019, with dyadic stride $q$ and first absolute time $(n+1)q+1-P$ at sample $n$. $H$ denotes its fixed nonperiodic signature. Linearity applies to the response to the recorded genuine sources. Recomputing the nonlinear background after deleting a bond would be a different experiment. [Filter](../rule30-019/README.md) · [Sharp density calculation](../rule30-022/README.md)

## Outermost bond and two equal-pair controls (Lean)

$S_0(t)=1$ for $t\ge1$ by the first two singleton diagonals. For any even $B\ge2$ and $q\ge B+P-1$, its filtered response is exactly zero for $P\ge2$, and exactly $H$ for $P=1$. If $R$ shifts west one site and $f_B(x)=[x<-B]$, then $(L+R)f_B=e_{-B}$. The response after $s$ ticks is $L^s f_B+R^s f_B$. The translated half-line stays west of the center. In the lagged, dyadically sampled free field, the only possible noncentral bit is at coarse site $-1$. At the later phase it sees the second site of the front, whose value alternates and is one at the required odd age $q+1-B$. At the earlier phase it sees zero at the leading front for $P=1$ and the unchanged black interior for $P\ge2$. A sole central coarse bit has constant additive center trace and disappears under the final difference. Lean also checks that deleting this moving source leaves the full filtered readout unchanged for $P\ge2$. [Formal proof](Ray.lean)

For the **total** aggregate, $B=2,q=4$, the paired samples $n=0,2$ both read zero for lag 2 and both read one for lag 3. Lean derives these exact values from the actual singleton filter theorem. They refute a flip for all parameters in the genuine evolution. They concern a single early pair for each lag. The previously recorded lag-one example flips at the same pair. [Earlier control](../rule30-022/README.md)

## A criterion for every inward layer (conventional proof)

Fix $h\ge1$. Suppose its actual firing word $S_h(t)$ repeats every $p$ ticks from cutoff $B$, where $p$ is a power of two. Choose $B$ even, $p\mid B$, $B\ge h+2p$, $p\mid P$, and dyadic $q\ge B+P$. Let $V_{\rm phys}$ be the linear packet at age $B+p+1$ from the **single block** of this layer's emissions at ages $B+1,\ldots,B+p$. The complete infinite layer has filtered response

$$
V_{\rm phys}(-B)\, H(n) \quad\text{for every }n\ge0.
$$

In particular $h>p$ guarantees zero. For $h\le p$ the one-block bit decides. These are sufficient clock and cutoff alignments. No assumption on the center sequence is used.

1. At ages $B+1+kp$ restrict the field to sites $py$. By Frobenius, $L^p$ on those sites acts as one coarse Rule 150 step. Put $b=B/p$ and $V(y)=V_{\rm phys}(py)$. Periodic firing makes each later block exactly the translate of the first by $-p$ per block. The restricted states therefore obey $z_{k+1}=Lz_k+R^k V$. The startup $z_0$ consists only of the possible emission at age $B$, projected to the coarse lattice. Its position, when present, is strictly between $-b$ and $0$.
2. An emission at age $B+1+s$, $0\le s<p$, starts at $h-B-1-s$ and propagates $p-1-s$ ticks. Thus all of $V_{\rm phys}$ lies in $[h-B-p,h-B+p-2]$. Consequently $V$ is supported on $[-b,-1]$. For $h>p$, even $V(-b)$ is zero. The left support bound on the actual block is kernel-checked in `beyond_clock`.
3. For each $y$ where $V(y)=1$ add the half-line $[x<y]$ to a field $U$. Then $(L+R)U=V$ and direct induction gives $z_k=L^k f+R^kU$, where $f=z_0+U$. The translated term always reads zero at the center. The field $f$ is zero on $x\ge0$ and has one constant value $d$ everywhere on $x<-b$, with $f(-b)=d+V(-b)$. Strict inequality in the startup location matters here.
4. Write $q'=q/p$, $P'=P/p$. Both absolute observation phases have the form $B+1+kp$, so they really are readings of this same coarse evolution. At sample zero the later and earlier relative coarse ages are $q'-b$ and $q'-b-P'$. At coarse site $-q'$ the earlier light cone sees only $d$. The later cone reaches $-b$ by exactly one fastest path. Its reading is $d+V(-b)$. At every site $j q'$ with $j\le-2$ both cones see the same constant. At $j\ge1$ both see zero. Thus the lagged field, sampled on the $q'$-lattice, consists of a central bit and $V(-b)$ at $-1$. Another application of Frobenius evolves this sampled field from one filter sample to the next. The center bit gives a constant, the neighboring bit gives $V(-b)g(n)$, and differencing leaves $V(-b)H(n)$.

Equivalently the deciding bit can be computed without propagating an unbounded field. It is the sum over $0\le s<p$ of $S_h(B+1+s)$ times the coefficient of $X^{p-h}$ in $(1+X+X^2)^{p-1-s}$, with a negative-degree coefficient taken as zero. The exponent is the displacement beyond the fastest left path. At $h=p$ the bit is the parity of the clock word. For example a prescribed ray firing once per clock at $h=p$ retains all of $H$. This is a control on the geometric argument, without a claim that the singleton has that firing word. A direct spacetime check compares the genuine depth-three ray and a prescribed depth-two ray firing on the identical odd ticks. [Control script](check_controls.py) · [Output](evidence/controls.log)

## Simultaneous application to the singleton

| Western bond depth | Actual firing clock or reason | Filtered result at aligned parameters |
|---|---|---|
| 0 | Fires every tick after age zero | Zero for lag at least two |
| 1–2 | Both bonds contain the eventually white $D_2$ | Zero |
| 3–5 | Common clock 2, smaller than each depth | Zero |
| 6–11 | Common clock 4 | Zero |
| 12–17 | Common clock 8 | Zero |
| 18–23 | Common clock 16 | Zero |

Depth 3 is a live test. For ages $t\ge2$, $D_3(t)$ is the odd-age indicator and $D_4(t)=1$, so the ray fires on every odd tick. For the table, the established singleton clock theorem gives period $2^u$ on all diagonals through $6u$ by age $12(2^u-1)$. Include depth $h+1$ when choosing the clock for the bond. For any proposed center period $P_0>0$ and onset $T$, choose lag $P=16P_0$, a multiple of 16 for $B\ge\max(T,192)$, and dyadic $q\ge B+P$. All six rows of the table then apply at the same observations. Increasing the lag to a multiple preserves any proposed center period. [Clock theorem](../rule30-009/Parity.lean) · [Official depth-three and depth-four laws](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean)

The aggregate of all layers of depth at least 24 consequently equals the complete filtered aggregate at these samples, even without the period hypothesis. If the center had the proposed period, this interior aggregate alone would have to meet the sharp positive disagreement density from RULE30-022. The result gives no contradictory upper bound for it. The clock bound used in the table gives 32 at depth 24, and the inequality $h>p$ stops applying with that bound. The true clock or block parity can yield further zeros. A finite strip, even a wide one, leaves contributions from depths growing with observation age.

The outer-ray identity, its removal from the aggregate, both concrete equal pairs, and the one-block causal bound passed the partial-claim checker. The general coarse-layer theorem and its 24-layer consequence are paper proofs. David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived and formalized the results as indicated. [Reproduction script](replay.sh) · [Verification records](evidence/) · [Checksums](SHA256SUMS)
