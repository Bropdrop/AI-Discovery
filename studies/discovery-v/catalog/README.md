# Screening generating functions by their first differing coefficient

For each normalized equation $U=xF(x,U)$, this program decides whether its solution is the same series as a proposed model $T=xG(T)$ modulo a specified integer. A failed comparison returns the first differing degree and its nonzero residue. A successful comparison proves equality in every degree. The input is an archived generating-function equation. A short comparison with archived terms catches transcription and offset mistakes before classification.

## What the scan found

| Quantity | Full pinned input |
|---|---:|
| OEIS records in the platform catalog | 18,452 |
| Name or formula lines containing both literal `A(x)` and an equality sign | 1,707 |
| Lines yielding a supported normalized equation and passing the term check | 51 |
| Distinct supported maps / distinct records | 44 / 44 |
| Other catalog records | 18,408 |
| Univariate / genuinely bivariate maps | 7 / 37 |
| Equal all-degree comparisons / first-difference counterexamples | 37 / 3,131 |
| Records with at least one equal comparison | 11 |

Each map was compared with two model families, six arities (2,3,4,5,7,8), and six moduli (2,3,4,5,8,9). Distinct model choices can coincide over a quotient ring. For example, the two binary models coincide modulo two. The grid counts measure performance on proposed identities. Of the 44 supported maps, eight have the accepted equation in the OEIS name field. The other 36 come from formula fields. The ledger preserves the source wording, canceled polynomial, exact translated rows, record SHA-256 and every comparison. An accepted formula field remains a premise for identifying its model with the intended sequence unless a separate source bridge has been supplied.

The A363560 calculation determines every term in the surviving class. The mod-4 results refine the recorded A368633 and A368634 parity patterns. A369083 supplies a separate mod-3 conclusion alongside its recorded parity question. A targeted history check recovered an earlier proof of A363560's support, and found earlier parity proofs. These results carry no claim of historical priority. [History and source notes](sources/history.md)

* **A363560.** From Hanna's literal cubic equation over the integers, the reduced series $A-1$ is $xC_7(x^7)$ modulo 3. Here $C_7=1+tC_7^7$. Thus $a(7k+1)$ is the septenary Fuss–Catalan number $\binom{7k}{k}/(6k+1)$ modulo 3. All other positive coefficients vanish modulo 3. For example $a(29)\equiv0$ and $a(36)\equiv2$. Lean proves existence and uniqueness of both series, cancellation in the original integer cubic and the exact equality of coefficients with the septenary solution. The binomial expression follows by the classical Lagrange inversion formula. [OEIS](https://oeis.org/A363560) · [Prior support proof](https://www.trureturing.org/research/oeis-a363560-cubic-ninth-power-substitution-mod-three/)
* **A368633, A368634 and A369083.** The quartic formula-field matches led back to Hanna's three defining equations involving $A(-x)$. A368633 agrees with ordinary Catalan modulo 4 in every degree. For the three entries respectively, every positive even coefficient vanishes modulo (6,4,3) and $a(2k+1)\equiv C_k$ in that modulus. The mod-6 consequence for A368633 is outside the predeclared grid. Lean proves the coefficient results for the literal integer equations and uniqueness and existence of their integral solutions. [A368633](https://oeis.org/A368633) · [A368634](https://oeis.org/A368634) · [A369083](https://oeis.org/A369083)
* **A119370.** Its cubic-degree coefficient is 6, while that of ordinary Catalan is 5. All previous coefficients agree. The source-level Lean theorem proves that the first difference is $+1$ over the integers and remains $+1$ over every nontrivial residue ring. This refutes the proposed Catalan model for this series. The separately recorded OEIS conjecture concerning an exponential sum is a different assertion. [OEIS](https://oeis.org/A119370)

The sample includes A243760 as a deliberate rejection. Its accepted-looking rational implicit expression does not have an exact polynomial quotient in the required normalization. The earlier differential-equation work on A243760 and the previously proved assertions about A186997 are independent of this screen.

## The mathematical certificate

Write $F(x,z)=\sum_{i=0}^D x^i F_i(z)$ and assume $G(0)=1$. The polynomial

$$
N(z)=\sum_{i=0}^D z^i F_i(z)G(z)^{D-i}-G(z)^{D+1}
$$

is computed in the residue ring. The recursions uniquely determine both series because the coefficient of degree $n+1$ depends only on coefficients of degrees at most $n$. If $N=0$, then $U=T$. Otherwise let $c z^j$ be the first nonzero term of $N$. Then $U,T$ agree through degree $j$ and $[x^{j+1}](U-T)=c$.

Indeed $F(x,U)-F(x,T)=(U-T)Q$ for a series $Q$. Substitution of $T=xG(T)$ gives

$$
(U-T)(1-xQ)G(T)^D=xN(T).
$$

Both factors multiplying $U-T$ have constant term 1. Also $T=x+O(x^2)$. Consequently the first coefficient and its degree are preserved in precisely the claimed way, even over rings with zero divisors. The two model families use $G(z)=(1+z)^d$ and $G(z)=1+z^d$. For an original univariate equation $A=1+x\Phi(A)$ the test reduces to comparing the coefficients of $\Phi(1+z)$ and $G(z)$.

The input normalizer uses the recorded constant $a_0$ and first clears rational denominators whose constant values are nonzero over $\mathbb Q$. After substituting $A=a_0+U$ it divides each positive $x$-row exactly by the factor $H(U)=P(0,a_0+U)/U$ of the residual equation $P=0$. It requires $H(0)\ne0$. Cancellation is justified in the characteristic-zero domain before reduction. This order matters for A363560, for which $H(0)=3$. The supported branch has integer coefficient rows and its recurrence constructs integral coefficients.

For the reflected equations put $A=E+O$ with even part $E$ and odd part $O$. The original definitions reduce over the integers to $A=1+x(E^2+bEO+O^2)$ with $b=6,4,3$. Extracting even powers gives $E=1+bxEO$. Thus $E=1$ modulo $b$ and $A-1=x(1+(A-1)^2)$. The unique solution is $xC(x^2)$. For A368633 one also has $6\equiv2\pmod4$, which gives $A=1+xA^2$ modulo 4. The denominator-cleared literal OEIS equations have unique integer solutions since the equivalent recurrence is triangular.

## Reproduce the scan

Run the commands from this directory. The detector uses only the Python 3.10+ standard library. The 14-record sample is available offline. Its byte-for-byte OEIS records are accompanied by a small catalog projection containing only the required IDs.

```sh
python3 -m unittest discover -s engine -p 'test_*.py' -v
python3 engine/discover.py sample/catalog.json sample/seq /tmp/polymaps-sample
diff -u sample/expected/summary.json /tmp/polymaps-sample/summary.json
cmp sample/expected/ledger.json /tmp/polymaps-sample/ledger.json
python3 engine/fetch_inputs.py /tmp/polymaps-inputs
python3 engine/discover.py /tmp/polymaps-inputs/catalog.json /tmp/polymaps-inputs/seq /tmp/polymaps-results
cmp results/summary.json /tmp/polymaps-results/summary.json
cmp results/ledger.json /tmp/polymaps-results/ledger.json
```

The public inputs and content hashes are locked in [fetch_inputs.py](engine/fetch_inputs.py). The full scanner opens all 18,452 selected archive records. It accepts only offset zero, an ordinary generating function and the explicit algebraic syntax recognized by the parser. It tests up to nine archived terms, including the constant, and requires at least four. It reads only name and formula fields. Parameterized maps, unknown functions, singular characteristic-zero branches and power or expansion budgets can prevent normalization. The rejection counts are in [summary.json](results/summary.json). The parsed field can supply an additional formula independent of the problem the catalog lists for the same sequence. Automated extraction alone does not prove that an alternate formula follows from an entry's name.

## Reproduce the formal certificates

The checked sources use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Point `--project` at the prepared formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, including its Mathlib cache. The complete [dependency lock](sources/dependency-pins.json) includes the upstream URLs. The verifier checks the toolchain and ten checkout revisions, builds the local modules into a temporary directory, regenerates the certificate source from the checked-in ledger and invokes Lean, checks every local theorem’s transitive axioms against the standard three, and replays each compiled module with leanchecker. The verifier also scans the complete local source closure for proof placeholders and native decision shortcuts.

```sh
python3 engine/generate_lean.py results/ledger.json /tmp/univariate.lean --all
python3 engine/generate_bivariate.py results/ledger.json /tmp/bivariate --all
python3 engine/check_lean.py --project /path/to/pinned/project
python3 engine/check_lean.py --project /path/to/pinned/project --all --jobs 2
```

The complete generators cover 504 univariate and 2,664 bivariate comparisons. The full run produced 23 univariate and 14 bivariate equalities. Of the 3,131 counterexamples, 1,224 begin in degree one and 1,434 in degree two. The latest first disagreement occurs in degree 11. [Detailed counts](results/metrics.json) The univariate statements refer to the canonical constructed solutions. The bivariate conclusions apply to every series satisfying the displayed normalized integer row equation after coefficient reduction. The elementary triangular construction gives existence and uniqueness for these normalized maps. A separate verified higher-level bridge gives the literal-source statement for A363560. The reflected and A119370 modules also begin at the literal definitions. The hand-checked correspondence from OEIS prose to symbols, and identification of any auxiliary formula with the primary sequence, remain distinct from the kernel calculations.

The output format `[kind,arity,modulus,null]` denotes an all-degree equality. A final pair `[degree,residue]` denotes the least index of disagreement and the residue of source minus target. Even if several rows describe the same comparison after modular reduction, the ledger retains the original integer map. [Full ledger](results/ledger.json) · [Sample tests](results/python-tests.txt)

OEIS material is distributed under CC BY-SA 4.0. Source lines and records retain their contributors' names. The detector's new mathematical analysis and generated classifications are identified separately in this study. [OEIS license](https://oeis.org/wiki/Legal_Documents) · [Pinned OEIS archive](https://github.com/oeis/oeisdata/tree/091a90f51479669655f4e46343867ea2abd5d4ff) · [Pinned catalog](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/738f7fc3f583c63f8be17d069927ee9c1aa64363/data/extra2.json)
