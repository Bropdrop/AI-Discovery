# Independent review request · Exact signed Catalan congruences for OEIS A186997

**Version under review.** Bropdrop, *Exact signed Catalan congruences for the coefficients of OEIS A186997*, November 28, 2026, release candidate v0.3.0-rc.1. The four-page PDF has SHA-256 `8f8ba6fa79ed610eafcb81b17e0557453d7099f234f0d2b22a746e62f849f7cc`. We seek a mathematical assessment of both exact orders, the credit due for their ingredients, and the correspondence between the printed theorem and the Lean statement. The manuscript and a kernel replay are available for inspection. [PDF](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/publications/a186997-residuals/signed-residuals.pdf) · [Source](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/publications/a186997-residuals/signed-residuals.tex) · [Project provenance](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/PROVENANCE.md)

## Statements to assess

Let $A=\sum a_nx^n$ be the unique integer formal series satisfying $A=1+xA^3+x^2A^4$, let $C_j=\binom{2j}{j}/(j+1)$, and let $v$ denote the exponent of two in a nonzero integer. For every $h\ge2$ the first assertion is
$$
v(a_{2h-1}+C_{h-1})=v(C_{h-1})+1+v(h(h-1)).
$$
For $h=1$ the signed sum is $2$. For every $h\ge1$, set $L=4hC_{h-1}$. The second assertion is
$$
v(a_{2h}+L)-v(L)=
\begin{cases}
1,&h=1\text{ or }h\text{ even},\\
5,&h=3,\\
3+v(h^2-1),&h\ge5\text{ odd}.
\end{cases}
$$
Both residuals are nonzero. Hanna supplied the sequence; Cameron and Yildiz's false-row count is $f_n=a_{n-1}$. Yildiz proved its parity. Bala conjectured the **individual** coefficient orders in 2016. The signed refinements and their cancellation argument first appeared within this project in its preceding research note. Earlier independent proof of either signed refinement remains a historical question. [Original entry](https://oeis.org/A186997) · [Bala's revision](https://oeis.org/history?seq=A186997&start=30) · [Enumeration](https://arxiv.org/abs/1106.4443) · [Parity](https://arxiv.org/abs/1106.5187) · [Earlier project note](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-iv/arithmetic/next-binary-order.md)

## Independent proof route and questions

1. Let $u=xC(2x)$ and $D=u^2 C(u^2)$, where $C(z)=1+zC(z)^2$. Eliminate $u,D$ to show $xA=u-D$. Does the formal branch follow from the initial coefficient and uniqueness without an analytic square-root assumption?
2. In degree $N=2h+r$, $r\in\{0,1\}$, expand $u-\sum_{k\ge1}C_{k-1}u^{2k}$. Using the ballot coefficient for $[z^j]C(z)^m$, independently find the minimum order after the $k=h$ term is removed. Does the unique-next-term argument in even degree include $h=2$ and $h=3$?
3. At odd $h\ge5$ the $k=h-1,h-2$ terms tie in degree $2h+1$. Check the exact rational sum, including its odd denominator and its cubic factor $2h^3+5h^2+2h-45\equiv4\pmod8$. Does every remaining term have strictly greater order? At $h=3$, does the term contributed by $u$ take precedence? A direct source check gives $a_6+12 C_2=3840$.
4. Does a published weighted-Catalan congruence, colored-Dyck enumeration or prior truth-table result already imply the **signed** conclusions with the stated exactness? A reference, theorem number and index translation would establish the overlap. [Dyck enumeration, Example 4.6](https://arxiv.org/abs/1602.03550) · [Deutsch–Sagan](https://arxiv.org/abs/math/0407326)

## Formal cross-check

The top-level declaration is **`GovernedDiscovery.A186997.Signed.full_signed_corrections`**. It asserts unique existence over $\mathbb Z[[x]]$ and both nonzero residuals with exact exponents. The same module contains `source_signed_odd_all` and `source_signed_even_all`. On the odd-$h$ branch `evenExcess` uses $v(h-1)+v(h+1)$, equal to $v(h^2-1)$ there. The Lean orders apply to the natural absolute values of integers. [Final declarations](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/A186997SignedResolution.lean)

For a focused audit, trace `coeff_decomposition` to `source_tied_order`, `source_long_tail` and `source_pair_assembly`. The intermediate assembly theorem takes the order of the pair as a parameter; the final theorem supplies the separate proof. Whole-project replay uses Lean 4.33.1 and the pinned Mathlib. Numerical tests add examples and have a separate script. [Series](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/governed-discovery/lean/A186997Series.lean) · [Pair](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/A186997SignedPair.lean) · [Tail](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/A186997SignedTail.lean) · [Assembly](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/lean/A186997SignedAssembly.lean) · [Replay](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/studies/discovery-v/verification/anonymous-full-replay.txt) · [Arithmetic check](https://github.com/Bropdrop/AI-Discovery/blob/614f584aafad816550c1456042113ca44f346fd4/publications/a186997-residuals/check.py)

A review can report a proof gap or counterexample with its first affected index, identify an equivalent prior theorem, or confirm the proof subject to named scope limits. Human review and historical priority have separate evidentiary requirements.
