# RULE30-008 — Which nonlinear sources can force a singular matrix?

**Wolfram Prize Problem 1 remains open.** For the actual singleton, every upper-triangular entry of the RULE30-007 future-source matrix with an even exponent gap equals the parity of a single *later* source cone. All contributions from the first block cancel. This gives a test on disjoint time intervals. To escape singularity on an even-step progression, the first interval in each row must have odd parity and every subsequent interval must have even parity. We establish the test and its sharp parity limitation. Whether the adjacent-black pairs of Rule 30 must violate it at arbitrarily late exponents remains unresolved. [Lean proofs](Extension.lean)

## The graph certificate and the role of the reference

Write $a_i=2^i+18$. Let $K_n(t,x)$ denote the accumulated Rule 30 bond sources at site $x$ after $n$ updates starting at age $t$. For selected exponents $e_0<\cdots<e_{N-1}<b$, use
$$
E(i,j;b)=K_{2^j}(a_i,0)+K_{2^b}(a_i,0),\quad Q_{uv}=E(e_u,e_v;b),\quad z(i,b)=E(i,i;b).
$$
Source and matrix arithmetic is over $\mathbf F_2$. Restricting the exponents to a subsequence restricts both row and column indices by the same map. The pivot time stays attached to its exponent. With the same reference $b$, the resulting matrix is exactly the principal submatrix. Changing the reference changes the entries.

For any finite binary matrix, a zero diagonal gives a singular singleton. Otherwise draw an arrow $u\to v$ for each nonzero off-diagonal entry. On a shortest directed cycle, an arrow to a nonsuccessor would shortcut the return path to form a shorter cycle. The principal submatrix on the cycle therefore has one diagonal one and one successor one per row. Its product with the all-ones vector is zero. This includes a cycle of length two. Conversely an acyclic graph admits a topological ordering, in which the unit-diagonal matrix and all its principal submatrices are triangular and invertible. Singularity of a principal submatrix suffices because the chosen exponents may be restricted. The graph classification is classical. [Choi, *The number of small covers over cubes*](https://msp.org/agt/2008/8-4/agt-v8-n4-p19-p.pdf)

The actual reference family has an additional property,
$$E(i,j;b)=z(i,j)+z(i,b).$$
Indeed, the two copies of $K_{2^i}(a_i,0)$ cancel. Every directed cycle has an edge that goes upwards in exponent order. Such an edge gives a zero diagonal for the same lower exponent, with either $j$ or $b$ as reference. More generally, if a selected matrix is singular, it has either a zero diagonal at $b$ or a zero diagonal at a larger selected exponent taken as reference. Otherwise its diagonal would be one and every entry above it zero. All witnesses so obtained stay in the selected residue class and beyond the selected onset. This explains exactly why searching larger cycles supplies no additional class-level mechanism once changes of reference are allowed. [Restriction, shortest-cycle and extraction proofs](Extension.lean)

## Cancellation of the first block

Write $U_t(x)$ for the singleton spacetime, $Lv(x)=v(x-1)+v(x)+v(x+1)$, and $B_t(x)=U_t(x)U_t(x+1)$. The update gives $U_{t+1}=LU_t+B_t$. Thus $K_0(t)=0$, $K_{n+1}(t)=LK_n(t)+B_{t+n}$, and
$$K_{q+s}(t)=L^s K_q(t)+K_s(t+q).$$
A parity of a source cone counts adjacent-black pairs with their propagation weights modulo two. It can be computed independently by the displayed recurrence.

**Late-cone identity.** For $8\le i\le j$, $b=j+2h$ and $h\ge 0$, put $q=2^j$, $p=2^b$, $t=a_i$. Then
$$
\boxed{E(i,j;b)=K_{p-q}(t+q,0).}
$$
Only bond rows at ages $t+q,\ldots,t+p-1$ contribute to the right side. The cancellation on the left is a statement about those earlier sources in aggregate.

**Proof.** Set $v=K_q(t)$. Finite propagation gives support in $[-(t+q),t+q]$, with $t+q<3q$. If $i<j$, also $t+q<2q$, so $v(-2q)=v(2q)=0$. The diagonal case uses the singleton. At $t=q+18$, the actual cells at $-q,+q$ are $1,0$. At $t+q=2q+18$ they are again $1,0$ at $-2q,+2q$. The dyadic identity $L^qv(x)=v(x-q)+v(x)+v(x+q)$ and the light cone imply that $L^qU_t$ gives exactly these same two values. Subtracting it from $U_{t+q}$ gives $v(-2q)=v(2q)=0$ separately. The paired edge bits were proved for all these scales in RULE30-007. [Preserved baseline](../rule30-007/README.md)

For a dyadic $q$, multiplication of the three-tap operators $L^q$ and $L^{2q}$ gives the five surviving taps of $L^{3q}$ at $0,\pm2q,\pm3q$. The taps at $\pm q$ cancel. Applying $L^{3q}$ to $v$ therefore preserves its center. Its new support radius is less than $6q$. The next stride is $3(4q)$, whose nearest noncentral tap is $8q$, outside that support. Iterating with strides $3q,12q,48q,\ldots$ preserves the center through $p-q=q(4^h-1)$ updates. For $h=0$ this is the identity. In the cone splitting formula the two copies of $v(0)$ now cancel. The unchanged extreme edge bits are essential to this argument on the diagonal. [Formal kernel, edge, and localization lemmas](Extension.lean)

## The disjoint time intervals and the unresolved source constraint

Fix *any* $s\ge8$, $h>0$ and set $e_n=s+2hn$. In row $i$, interval $j\ge i$ starts at $a_{e_i}+2^{e_j}$ and ends just before $a_{e_i}+2^{e_{j+1}}$. Let $W_{ij}$ be its source cone parity at the center of its top row, with sources reset to zero at the start. These successive intervals of source ages are disjoint within each row. The identity and change of reference give
$$W_{ij}=z(e_i,e_j)+z(e_i,e_{j+1}).$$
Since $z(e_i,e_i)=0$, all admissible singletons on this progression have diagonal one **if and only if** $W_{ii}=1$ for every $i$ and $W_{ij}=0$ whenever $i<j$. The reverse implication follows by induction along each row. An even first interval immediately yields a zero diagonal. An odd later interval gives a choice of two same-class references, at least one of which yields a zero diagonal.

For every proposed exponent period $d>0$ and onset $M$, it would suffice to find one such violation in one progression beyond $M$ of step $2d$. Finding a violation in every residue class would be stronger. Neither assertion follows from the graph argument. Hypothetical eventual center periodicity forces all the dyadic discrepancies in an appropriate late exponent class to coincide. RULE30-007 then forces full rank for every selection there. A singular singleton in that class contradicts this. The implication in the formal proof has the official target and an explicit, still-unproved source hypothesis. [Shell characterization and prize implication](Extension.lean)

## Controls and stopping point

- At $i=j=8,b=10$, the late source parity is zero and the actual singleton matrix is singular. At $i=j=10,b=12$, it is one. Both are kernel checked from the localized identity and the kit's certified center bits.
- The even-gap qualification matters in Rule 30 itself. At $i=j=8,b=9$, the actual contrast is one while the late source parity is zero. The formal check uses the singleton center and both interior cells at offsets $\pm256$ at age 530. A short independent program evolves the actual row and the two source cones separately for four specified comparisons. [Program](controls.py) · [Exact readings](evidence/controls.json)
- Reflected Pascal evolution (Rule 102) starts from a singleton, obeys finite propagation and has exactly the same dyadic probes at ages $2^i+18$. Its right half stays white and its center stays black. Relative to the same Rule 150 operator its forcing is the single translated cell $U_t(x-1)$. Its genuine source matrix has ones on the diagonal and zeros above for **every** same-class selection, in fact for every ordered selection. This follows directly by applying the dyadic identity to its actual row. Thus these observed edge bits, source superposition and causal geometry are consistent with perpetual absence of the graph certificate. Rule 102 has different forcing and does not share Rule 30's expanding right edge. [Formal Rule 102 control](Extension.lean)

The missing dynamical step is a reason the *quadratic* source $U_t(x)U_t(x+1)$ must produce an even first interval or an odd later interval in the required classes. The verified identity removes the entire common initial block and isolates precisely which later correlations would have to be controlled. Further cycle enumeration cannot settle that question. Experiments stopped after the specified controls.

## Verification, attribution and preservation

David Boyd (Bropdrop / The Wolfpack) directed the investigation. OpenAI Codex developed the arguments, Lean proofs and replay. The principal-minor graph criterion has prior literature. The additive-kernel computation uses standard polynomial methods for linear cellular automata. The single-seed pivot data are inherited from RULE30-007. We make no claim of historical priority for the localization theorem. [Martin, Odlyzko and Wolfram](https://www-users.cse.umn.edu/~odlyzko/doc/arch/cellular.automata.pdf) · [Rowland on Rule 30 diagonals](https://www.complex-systems.com/abstracts/v16_i03_a04/) · [Source review](evidence/sources.json)

The replay script assembles a single official checker module from the byte-verified RULE30-007 source and the new extension. It checks the official kit commit, Mathlib commit and Lean 4.35.0 compiler, runs the official partial-claim checker and standalone kernel replay, audits every assembled local declaration's transitive axioms, then reproduces the finite controls. The two kit checkouts used for replay share a machine and compiler. From this study directory, with Git, elan, Python 3 and the archived sibling studies available, run

```sh
sha256sum -c SHA256SUMS
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git /tmp/rule30-008-kit
git -C /tmp/rule30-008-kit checkout --detach 5fb591588cfa869bfdc47946799b5ddd70a903d1
(cd /tmp/rule30-008-kit && lake build Rule30PrizeKit)
bash replay.sh /tmp/rule30-008-kit
```

[Baseline manifests](evidence/baselines.json) · [Draft PR #11 receipt](evidence/baseline-pr11.json) · [Primary replay](evidence/replay-primary.log) · [Independent checkout replay](evidence/replay-independent.log)
