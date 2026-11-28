# Dyadic valuation histograms for A186997

Write $A(x)=\sum_{n\geq0}a_nx^n$ for the unique integer power series satisfying Paul D. Hanna’s equation $A=1+xA^3+x^2A^4$. For $m\ge0$, the $2^m$ consecutive odd indices from $2^{m+1}-1$ through $2^{m+2}-3$ have an exact valuation distribution. For every $r\ge0$, precisely $\binom mr$ of their coefficients have 2-adic order $r$. At the consecutive even indices obtained by adding three to each odd index, every coefficient has order three higher than its odd partner. Thus $\binom mr$ even coefficients have order $r+3$. Here $\binom mr=0$ if $r>m$. [OEIS A186997](https://oeis.org/A186997) · [Formal histogram theorem](../lean/A186997Histogram.lean)

For example, the 32 odd indices $63,65,\ldots,125$ give multiplicities $1,5,10,10,5,1$ at orders zero through five. The paired even indices $66,68,\ldots,128$ give the same multiplicities at orders three through eight. The index $2$ precedes all the paired even blocks. Its coefficient is $4$.

## Proof

Let $s_2(t)$ count the ones in the binary expansion of $t$. Write $C_n$ for the $n$th Catalan number. Peter Bala’s odd-index formula is $v_2(a_{2n+1})=v_2(C_n)$ for $n\ge0$. His even-index formula is $v_2(a_{2n})=3+v_2(C_{n-2})$ for $n\ge2$. The identity $v_2(C_n)=s_2(n+1)-1$ gives, for $h\ge1$,

$$
v_2(a_{2h-1})=s_2(h)-1,\qquad
v_2(a_{2h+2})=s_2(h)+2.
$$

In particular $v_2(a_{k+3})=v_2(a_k)+3$ for every positive odd $k$. The Lean proof imports the verified source-coefficient results underlying Bala’s two formulas. It uses the all-positive-even-index result there to cover $a_2$ as well. [Bala’s OEIS revision](https://oeis.org/history/view?seq=A186997&v=51) · [Verified coefficient formulas at the exact public commit](https://github.com/Bropdrop/AI-Discovery/blob/1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d/studies/governed-discovery/lean/A186997Resolution.lean) · [Deutsch and Sagan on Catalan valuations](https://arxiv.org/abs/math/0407326)

Set $h=2^m+j$ with $0\le j<2^m$. The top bit of $h$ contributes one and its lower $m$ bits are exactly those of $j$, so $s_2(h)=1+s_2(j)$. The orders at the paired indices are therefore $s_2(j)$ and $3+s_2(j)$. Among all $m$-bit words exactly $\binom mr$ have weight $r$, since one chooses the $r$ positions of their ones. The formal proof splits the words by their leading bit and applies Pascal’s recurrence.

For the first $2^m$ positive even indices $2,4,\ldots,2^{m+1}$ there is a different shift. Writing the index as $2(j+1)$ gives $v_2(a_{2(j+1)})=2+s_2(j)$ for every $j\ge0$, including $j=0$ since $a_2=4$. Exactly $\binom mr$ terms in this prefix have order $r+2$. The formal theorem is `even_prefix_histogram`.

Every nonnegative order occurs infinitely often at odd indices. For fixed $r$, each disjoint odd block with $m\ge r$ contributes $\binom mr>0$ such indices. The even blocks give the same conclusion for each order at least three. Among the positive even indices only $2$ has order two.

## Verification and provenance

The new formalization imports the six-module public proof at AI-Discovery commit `1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d`. It formalizes the dyadic counting consequences of that proof. The replay reads the original modules directly from the committed Git objects and compiles them together with the new module into an empty temporary directory. It uses Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The independent count test computes 513 exact integer coefficients directly from the defining equation and checks both paired blocks and the even prefix for $0\le m\le7$. [Public project provenance](https://github.com/Bropdrop/AI-Discovery/blob/1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d/PROVENANCE.md) · [Kernel replay](../qualification/binary/a186997-kernel.txt) · [Count test output](../qualification/binary/a186997-counts.txt)

From the directory containing `lean/` and `tests/`, supply the public repository checkout and a Lake project with the compiled pinned dependencies.

```sh
python3 -I tests/replay.py --upstream /path/to/AI-Discovery --dependencies /path/to/pinned-lake-project --bin /path/to/lean-4.33.1-linux/bin
python3 -I tests/check_histogram.py
```
