# Governed Discovery V

**The strongest structural result is a necessary and sufficient test for exact repunit support over every integer residue ring, for every polynomial driver of bounded degree.** The strongest sequence-specific result is a complete Lean proof of both signed 2-adic correction formulas for OEIS A186997. This candidate builds on the public v0.2 review commit `3044e70a63ba1ac106d5c50f94761af2780886f3`. [Structural manuscript](publications/weighted-repunit-support/weighted-support.pdf) · [A186997 manuscript](publications/a186997-residuals/signed-residuals.pdf) · [Draft review](https://github.com/Bropdrop/AI-Discovery/pull/3)

## Exact support over a composite modulus

Let $m,d>1$, $P(y)=\sum_{j=0}^d a_j y^j$ over $\mathbb Z/m\mathbb Z$, and $S=xP(S)$. This equation has exactly one solution. Let $R_0=0$ and $R_{k+1}=1+dR_k$. Set $c=a_0$, $q=m/\gcd(m,c)$ and $w=a_d c^{d-1}$ using integer representatives. The support of $S$ is precisely the positive $R_k$ if and only if **all three conditions** hold.

1. $q>1$.
2. $a_j c^j=0\pmod m$ for $1\le j<d$.
3. There are a prime $p$ and positive $u,r$ for which $q=pu$, $d=p^r$, $p\nmid w$ and $u\mid w^2$.

One short proof constructs $Q(y)=1+\sum_{j\ge1}a_jc^{j-1}y^j$, with $P(cy)=cQ(y)$. If $T=xQ(T)$, then $S=cT$. Divisibility reduces the question to normalized slope modulo $q$. The first absent coefficients force the intermediate terms of $Q$ to vanish. The remaining binomial equation reduces to the weighted Fuss–Catalan classification. The formal result includes zero divisors and $q=1$. [Complete general theorem](studies/discovery-v/lean/NonunitPolynomialSupport.lean) · [Arithmetic criterion](studies/discovery-v/lean/WeightedRepunit.lean) · [Existence and uniqueness](studies/discovery-v/lean/PointedPolynomialExistence.lean)

The degree assumption has mathematical content. Over $\mathbb Z/12$, $P=1+8y^3+6y^{12}$ produces precisely the positive ternary repunits. Modulo three the driver gives every such index. Modulo four its entire solution is $x+2x^{13}$. This construction admits arbitrarily high degrees. It refutes the unrestricted binomial converse. The complete characterization of unrestricted polynomials giving prescribed support remains open in this investigation. [Unbounded counterexample family](studies/discovery-v/lean/BeyondDegreeFamily.lean)

Stănică’s earlier valuation theorem implies the unweighted prime-power forward support. The all-prime digit-sum and valuation identities for the weighted Fuss–Catalan coefficients follow from classical ballot and Legendre identities. The candidate contribution is the precise weighted and arbitrary-slope inverse classification. **BOYD-THEOREM-001** remains an internal project designation. [Historical comparisons](studies/discovery-v/history/priority-matrix.md) · [Nonunit and automaticity literature](studies/discovery-v/history/extended-priority/priority.md) · [Source-level valuation proof](studies/discovery-v/lean/WeightedFussOrders.lean)

## A186997

Hanna’s sequence is defined by $A=1+xA^3+x^2A^4=\sum a_nx^n$. Write $C_n$ for the Catalan numbers and $v=v_2$. The formal source theorem establishes unique existence, nonvanishing of both signed residuals and their exact valuations at every positive index.

- For $h\ge2$, $v(a_{2h-1}+C_{h-1})=v(C_{h-1})+1+v(h(h-1))$. At $h=1$ the residual is 2.
- For $h\ge1$, set $L=4hC_{h-1}$. The excess $v(a_{2h}+L)-v(L)$ is 1 if $h=1$ or $h$ is even, 5 if $h=3$, and $3+v(h^2-1)$ for odd $h\ge5$. The final branch requires combining two terms with the same valuation before bounding the rest.

Cameron and Yildiz supplied the truth-table enumeration and Yildiz proved its parity. Peter Bala recorded the earlier individual valuation conjectures in 2016. The project’s v0.2 note already contained the signed corrections. The advances here are their all-index formal verification and standalone manuscript. The dated search did not identify an earlier independent statement of those corrections. [Lean theorem](studies/discovery-v/lean/A186997SignedResolution.lean) · [Earlier project note](studies/discovery-iv/arithmetic/next-binary-order.md) · [Historical audit](studies/discovery-v/history/priority-matrix.md)

## Discovery engine

From 18,452 archived OEIS catalog records, the parser normalized 51 source lines into 44 maps. It compared each map with 72 specified models. **37 comparisons give equality in every degree and 3,131 give an explicit first mismatch.** These are comparisons within a fixed model family. Eight normalized records use an equation in the OEIS name field. The other 36 use formula fields. Linking these to the original definitions requires separate justification. Many definitions lie outside the parser’s grammar. Every generated claim is recorded with its source line and its Lean certificate. Source correspondence for five named cases is documented separately. [Discovery pipeline](studies/discovery-v/catalog/README.md) · [Original definitions and earlier proofs](studies/discovery-v/catalog/sources/history.md) · [Independent regeneration](studies/discovery-v/verification/anonymous-catalog.txt)

For A368633 the coefficients equal ordinary Catalan numbers modulo 4 and shifted Catalan numbers modulo 6. A368634 gives shifted Catalan residues modulo 4, and A369083 gives them modulo 3. These statements use the literal reflected equations, with existence and uniqueness proved over the integers. A363560’s modulo-three reduction was already proved publicly. A119370 is a negative control against ordinary Catalan numbers. The difference in degree three is exactly +1. [Reflected coefficient proofs](studies/discovery-v/catalog/lean/ReflectedCatalan.lean) · [A363560](studies/discovery-v/catalog/lean/A363560Source.lean) · [Exact A119370 mismatch](studies/discovery-v/lean/A119370Bivariate.lean)

## External verification

A368635 is the first Left to Solve proof-checker acceptance recorded in the project registry. The official checker accepted Bropdrop’s proof at `abe5555c9f19c3b852155c0c32a8862db3f0c86a`. The archived verdict ZIP has SHA-256 `d6af116f2461a3ba7f6954847d9abda280626a59d2da42a946d752d836a78737`. At the November 28 capture, the proof PR was open and the official catalog had no named proof credit for Bropdrop. The recognition watch covers those two outstanding events. Earlier public parity proofs predate this submission. [Official job](https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/runs/46087756623/job/140801248374) · [Proof PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/15924) · [Durable verdict and source snapshots](studies/discovery-v/evidence/a368635/README.md)

## Research record

The registry keeps mathematical validity, formal verification, independent reproduction, historical assessment, external submission and official acceptance as separate fields. The existing v0.1 and v0.2 ledgers remain the authoritative records of their own releases. [Current registry](registry/discovery-v.json) · [Release, checksums and reproduction instructions](releases/v0.3.0-rc.1/README.md) · [Provenance](studies/discovery-v/provenance.md)
