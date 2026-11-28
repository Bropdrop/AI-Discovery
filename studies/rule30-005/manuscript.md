# Minimum ancestors and sparse rows in elementary cellular automaton 30

## The observation and its cost

Let $F(x)_i=x_{i-1}\mathbin{\mathrm{xor}}(x_i\lor x_{i+1})$ on the integer line. Write $h_x(t)=(F^t x)_0$, and let $\sigma h(t)=h(t+1)$. For any history with at least one finite realization, define

$$K(h)=\min\{\#\operatorname{supp}(x):x\text{ finite},\ h_x=h\}.$$

The minimum exists by well-ordering. RULE30-004's isolation theorem gives a finite list of all minimizing rows and a finite observation distinguishing that list within budget. A canonical representative can, for example, be selected by fixing an encoding of finite integer sets and taking the least code among minimizers. Only the minimum *cost* is intrinsic. The encoding does not impose any compatibility with cellular evolution.

The shift acts on history equivalence classes because $h_{Fx}=\sigma h_x$. Every black site in $Fx$ lies within one cell of a black site in $x$. Applying this to a minimizer gives $K(\sigma h)\le3K(h)$. The singleton attains the factor three. There is no nondecreasing law, even on the orbit in the prize question.

| Singleton age | Exact cost | All distinct minimum seeds |
|---|---:|---|
| 0 | 1 | $\{0\}$ |
| 1 | 3 | $\{-1,0,1\}$ and $\{-1,0,2\}$ |
| 2 | 3 | $\{-2,-1,2\}$ |
| 3 | 6 | $\{-3,-2,0,1,2,3\}$ and $\{-3,-2,0,1,2,4\}$ |
| 4 | 4 | $\{-4,-3,0,4\}$ |

The two age-3 minimizers map respectively to $\{-4,-3,0,4\}$ and $\{-4,-3,0,4,5\}$. Projection to the history therefore discards information needed to say whether this specific image is minimizing. Independently, the four consecutive sites $\{-3,-2,-1,0\}$ give an exact drop from four to three.

## Why finite certificates establish claims about entire histories

At tick $t$, the center depends only on $[-t,t]$. To enumerate all candidates consistent with observations through $t+1$, extend each surviving window by its two unknown exterior bits. Discard extensions exceeding the budget or predicting the wrong next bit. Induction on the window proves the restriction of every genuine global realization survives. This induction is part of the Lean proof. An empty list therefore gives a universal lower bound, even for seeds at arbitrarily distant sites.

For age 3, the first ten readings **1110011000** exclude every seed of weight at most five. The survivor counts through those readings are $1,2,4,7,10,6,3,3,1,0$. For age 4, **11001100** excludes every seed of weight at most three. At the optimal budgets, 13 readings at age 3 and nine at ages 2 and 4 leave precisely the windows displayed in the table. Every surviving window already uses the entire budget, so adding a black site outside the window is impossible. The actual rows give witnesses at all three ages. For the second age-3 seed, the shared left part and the kit's terminal substitution $101\sim11$ after the common leading right bit give equality for every future time. At age 1 the full two-seed classification is inherited from RULE30-004. At age 0 the first reading already forces the origin to be black. None of these arguments regards agreement on a finite prefix by itself as proof of identical infinite traces.

## A uniform estimate for population on every time progression

Let $x$ have leftmost black site $l$ and be white strictly to the right of $r$. Define the moving coordinates $z_j(t)=(F^t x)_{r+t-j}$ for integers $j\ge0$. The truncated vector of the first $W$ bits is an invertible dynamical system. Indeed $z_0$ stays fixed, $z_1$ toggles by $z_0$, and for $j\ge2$

$$z_j(t+1)=z_j(t)\mathbin{\mathrm{xor}}\bigl(z_{j-1}(t)\lor z_{j-2}(t)\bigr).$$

The inverse recovers bits successively in order of increasing $j$. If the first $W$ bits at ages $a$ and $a+d$ agree, they also agree at ages zero and $d$. At age $d>0$ the leftmost black cell is $l-d$. Its offset is $j=r-l+2d$. The same offset at age zero is $l-2d$, which is white. Thus any $W>r-l+2d$ distinguishes these two ages, independently of $a$. This proves the moving-window result even if $r$ is merely an upper support bound.

Fix $T\ge0$, $P>0$ and sample at $T+iP$. Let $L\ge0$. In any $M$ consecutive samples, the first $W=r-l+2MP+1$ bits are pairwise distinct by the preceding argument. At most $2^L$ samples can be white throughout $[L,W)$ since each such word is specified by its first $L$ bits. If $W<L$, the same upper bound follows from the injectivity of the longer prefix. This gives a count uniform in the starting sample.

**Theorem.** For any $k,L$ and integer $m>0$, there exists $B$ such that in *every* interval of $n\ge B$ sample indices, at most $n/m$ rows have at most $k$ black offsets $j\ge L$. Taking $L=0$ gives the full finite population. Equivalently the upper Banach density of the exceptional indices is zero.

**Proof.** For $k=0$, choose $M=m2^L$. A globally white tail beyond $L$ implies the white-block condition just proved. For the induction step, take $M=2m2^L$ and its associated $W$. If there are at most $k+1$ black sites beyond $L$, either $[L,W)$ is white or there are at most $k$ beyond $W$. Each set has a block bound of at most $1/(2m)$, by packing and by induction. Tile a common multiple of their two block lengths to add the estimates. This proves a common block bound of $1/m$. To extend to *every* sufficiently long interval, use a block bound of $1/(2m)$ and split into complete blocks and a remainder shorter than one block. For block length $w$, $n\ge 2mw$ suffices. The proofs supply recursive choices of all lengths. They give no center mismatch time.

## Indistinguishability and periodic tails

The kit supplies a two-sided inverse: prescribe the entire positive half $R$ and a temporal history $b$. Drive the positive half with $b$ and reconstruct leftwards by $x_{i-1}(t)=x_i(t+1)\mathbin{\mathrm{xor}}(x_i(t)\lor x_{i+1}(t))$. This yields a unique row $C(R,b)$. Thus $h_x=b$ exactly when $x=C(x|_{i>0},b)$. Finite realizations correspond exactly to finite positive halves whose reconstructed left half is eventually white to the left. This criterion can require arbitrarily many temporal samples. It supplies no finite decision algorithm for arbitrary given histories.

The controlled-response identities $011\sim01$ and $101\sim11$ remain valid after any shared finite prefix and under the actual left feedback. For $a\in\{0,1\}$, the words $(a\,\bar a)^n a1$ all have the same controlled response as $a1$, while each extra block adds one black site. In particular, $(10)^n11$ placed starting at site zero has the exact singleton center history and population $n+2$. The pinned kit already proves a stronger formula for the evolution of these stripe seeds. We provide a controlled-response derivation and explicitly credit that earlier result. The two age-one twins of RULE30-004 also arise from terminal equivalence after one update. The induced history shift can identify previously different histories: $\{-2,-1,0\}$ and $\{-2,-1,1\}$ differ in their initial center reading and agree at the center at all positive times. A rightmost disagreement in a pair of finite full rows always advances one site right per tick, so this merger concerns the observations alone.

Suppose the singleton center repeats with period $P$ from $T$. Each phase then has one fixed entire future history and one fixed minimum cost. The uniform density theorem still forces the actual rows of that phase above *every* fixed budget except on a set of upper Banach density zero. The old isolation theorem also makes the union of the phase minimizers finite. The actual rows have strictly increasing widths and therefore can visit that finite union only finitely many times. The finite phase cycle thus cannot lift to a cycle of actual minimum rows. These implications are compatible with a periodic sequence of observations. In particular, unbounded populations can occur inside the realization class of one fixed history even for the unconditional example above.

## An adversarial comparison and the remaining gap

Rule 90 supplies a concrete control. From a singleton its row polynomial over $\mathbb F_2$ is $(X+X^{-1})^t$. Factoring by the binary digits of $t$ gives exactly $2^{s_2(t)}$ distinct monomials, since the chosen subset sums of the distinct binary places are unique. Its center is white at every positive time: for even $t=2u>0$ the central coefficient is $\binom{2u}{u}=2\binom{2u-1}{u-1}$, and odd $t$ has no central monomial. Yet bounded population has upper Banach density zero even on any fixed progression. In any block of $2^b$ sample indices, the residues of $T+iP$ modulo $2^b$ repeat at most $\gcd(P,2^b)\le P$ times each. At most $\sum_{j=0}^q\binom{b}{j}$ residues have at most $q$ ones. Dividing by $2^b$ and letting $b$ grow proves the claim for each fixed $q$. At powers of two the population is exactly two, illustrating the difference between density and pointwise divergence. This comparison uses a conventional proof; the pinned kit separately formalizes Rule 90's center behavior.

For Rule 30 the two boundaries give an explicit observation width distinguishing shifted full rows. To win Prize 1 one must force a **fixed-site temporal disagreement** at some $t\ge T$ for each $P>0$. The invertible window moves with the right edge. Neither the inverse nor the cost bound transfers its witness to the center. The stronger hypothesis that equivalent finite nonzero rows always share a left endpoint would suffice, but is an open hypothesis in the official kit. Our twins and stripe families share their left endpoints and settle neither direction of that question. No unconditional $H(P,T)$ for a center mismatch was obtained.
