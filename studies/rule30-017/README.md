# RULE30-017 · Nonperiodicity of finite quadratic-source contributions at the fixed center

Every nonempty odd-sized finite selection of positive-age quadratic-source rows of the singleton has a center response with no eventual period, after alignment at a common observation time. This includes every individual source row and every consecutive block of odd length. For the age pairs used in the prize reduction, perpetual center agreement would require the difference of the two complete future-source responses to have no eventual period either. The latter is a necessary condition on cancellation. The official prize problem remains unresolved. [Formal source](SourceMemory.lean)

## A finite block with a persistent boundary bit

Work over the binary field. Let $Lz(x)=z(x-1)+z(x)+z(x+1)$ be Rule 150 and $Q_a(x)=u(a,x)u(a,x+1)$ the actual Rule 30 source. Then $u_{a+1}=Lu_a+Q_a$. The singleton has black cells at $-a,-a+1$ for $a\ge1$ and white cells outside $[-a,a]$. Hence $Q_a(-a)=1$ and $Q_a(a)=0$.

For selected ages $a\le b$, evaluate their state immediately after the emission at age $b$. Each contributes $L^{b-a}Q_a$. Its western bit at $-b$ is one, its eastern bit at $b$ is zero, and all sites farther out are zero. There is just one fastest path to either edge. XOR therefore leaves an asymmetric outer pair whenever the number of selected ages is odd. This argument aligns contributions at the same **absolute** time. [Singleton boundary theorems](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b984d26df4885564eced98164cad388bd2/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)

For a finite field $z$, set $s_k(z)=z(-k)+z(k)$. Direct expansion gives
$$
s_1(z)=(Lz)(0)+z(0),\qquad
s_{k+2}(z)=s_{k+1}(Lz)+s_{k+1}(z)+s_k(z).
$$
If the center trace of $L^t z$ had period $P>0$ after $T$, the same period and onset would hold for every $s_k(L^t z)$ by induction. If $k$ is the outermost asymmetric pair of $z$, that pair advances to radius $k+t$ at tick $t$. At radius $k+T+P$ the pair is unequal at tick $T+P$ and equal at tick $T$, contradicting the lifted period. This proves the finite-block result. A reflection-symmetric initial field, in turn, stays symmetric under $L$ and its center bit stays constant.

## What cancels between two restarts

Let $N_A(t)$ be the field built from the actual quadratic sources at ages $A$ through $A+t-1$, starting with zero. Then
$$
u_{A+t}=L^t u_A+N_A(t),\qquad
N_A(n+t)+N_{A+n}(t)=L^t N_A(n).
$$
Both sums on the left in the second identity end at the same physical age. Every common source cancels exactly. For $A\ge1$ and odd $n$, the resulting fixed-center stream is nonperiodic by the finite-block theorem. In contrast, the additive singleton has $Q=0$ in its own update and generates no such stream. Rule 30 supplies every source in this calculation. Rule 150 transports its contribution in the exact expansion. [Earlier first-layer result and cancellation examples](../rule30-007/README.md)

There is a separate obligation for the **even** age gaps of the prize comparison. Let $B$ be odd and $A+2<B$. In row $B$, the two sites at radius $B-2$ have different colors. The second western diagonal is white, while the second eastern diagonal has color $B\bmod2$. Both sites are outside row $A$. Consequently the finite packet $u_A+u_B$ is asymmetric, so its additive center trace has no eventual period. If $c(A+t)=c(B+t)$ for every sufficiently late $t$, then at every such tick
$$
N_A(t,0)+N_B(t,0)=\big[L^t(u_A+u_B)\big](0).
$$
The left side must therefore be nonperiodic. Here both sums have the same duration and end at different absolute ages. The proof covers all admissible dyadic pairs of sufficiently large gap, all onsets, and all positive candidate periods for this **source** stream. It does not infer nonperiodicity of the physical center from nonperiodicity of either summand.

## A cancellation control and the remaining gap

At every odd age $a\ge1$, let an artificial forced additive evolution emit a single bit $e_{-a}$. At age $a+1$ emit $Le_{-a}$. Starting from zero, the first emission leaves a bit strictly west of the center. The second cancels the entire field. Repeating these pairs keeps the complete center signal zero forever. The artificial rows have the same western and eastern endpoint bits as the true quadratic sources, so the odd-selection argument applies to them as well.

The actual sources exclude this exact reset. For every $a\ge2$, $LQ_a+Q_{a+1}$ is one at $-a$. Indeed $Q_a$ reads $0,1,0$ at $-a-1,-a,-a+1$, and $Q_{a+1}(-a)=0$ by the white second western diagonal. This survives in the field after two emissions. Its eventual contribution at the center can still be canceled by later emissions. The remaining prize step is to exclude exact tracking of the prescribed additive center trace by the *complete* difference of future quadratic sources for a suitable pair in every required exponent progression. A proof must use correlations beyond the endpoint parity and the two-tick failure of an exact reset. [Kernel-checked control and actual two-source identity](SourceMemory.lean)

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex developed and formalized this extension. The official kit supplies the singleton, the diagonal recurrence and its boundary phases. RULE30-007 supplied the source decomposition and a detailed analysis of the first two emissions. No priority claim beyond this research lineage is made.

Reproduce with `bash replay.sh /path/to/Rule30PrizeKit`. The pinned Lean 4.35.0 replay runs the official partial checker, standalone kernel checker, and transitive axiom audit. The two recorded runs use separate checkouts on the same host, one at the official revision used for RULE30-016 and one at the earlier lineage revision. [Verification logs](evidence/) · [SHA-256 manifest](SHA256SUMS)
