# RULE30-011 · A two-tick compression and its four-tick limit

David Boyd (GitHub Bropdrop) directed the investigation. OpenAI Codex derived the results and prepared the Lean proofs. The parent is the preserved RULE30-010 head `2d1897b20f36dff78c510d7e298739b8eec3b4dd`. Wolfram Prize Problem 1 remains unresolved here.

## Compressing the neighboring terms

In coordinates moving with the carried bit, write the five input bits in order as $l,a,b,c,d$. Two Rule 30 ticks return $l+G(a,b,c,d)$ at that coordinate, with $G=(1+a+b)(c\lor d)$. Both formulas use addition in the binary field. The first follows by substituting the local rule twice, or by the Boolean cases in `squared`.

For a second row write the neighbors as $A,B,C,D$ and let $\Delta a=a+A$, and similarly for the other bits. The exact nonlinear correction obeys

$$\Delta G=(c\lor d)(\Delta a+\Delta b)+[A=B]\big((1+d)\Delta c+(1+C)\Delta d\big).$$

Indeed, difference the two factors of $G$ by inserting the mixed product $[A=B](c\lor d)$. In the OR factor use $c\lor d=c+d+cd$ and $cd+CD=d(c+C)+C(d+D)$. This proves that the two nearest neighbor differences enter with the same coefficient. It also gives a linear operator on discrepancies after the early and late rows are fixed. The theorem `propagate` proves equality with the actual two-tick discrepancy. Successive such operators compose along the actual two histories by substitution. Their entries depend on those histories. Equality of readouts on the actual discrepancy does not identify every coefficient of the archived path operator on freely chosen test vectors.

## Does that reduction survive doubling?

Flipping both nearest inputs leaves $G$ invariant. For four ticks define $F(v)$ as the response to the eight neighboring bits packed in $v$, with the carried input set to zero. The carried bit adds independently at any depth by `carry`. In the archived singleton comparison of lag 384 at right depth 4370, take the eight neighbors at ages $2450+4k$ and $2450+4k+384$ for $k=0,5,8,9,10,11$. The official singleton rows give the following six pairs of bytes in that order.

```
(179,75)  (253,6)  (100,248)  (251,233)  (171,93)  (27,139)
```

For **every** nonzero eight-bit vector $v$, at least one listed pair $(x,y)$ satisfies

$$F(x+v)+F(y+v)\ne F(x)+F(y),$$

where byte addition denotes bitwise XOR. The finite proof evaluates the four-tick local rule exactly on the 256 possible directions. It uses the six pairs from the actual singleton. The shifted arguments are tests of an identity of the Boolean function and need not occur in that history. See `window_cell`, `singleton_probes`, and `four_tick_null`.

Consequently there is no common silent direction at four ticks for arbitrary inputs. In particular, $F$ cannot factor through any linear projection of rank below eight, since every vector in its kernel would be silent. This rules out carrying the two-tick quotient unchanged through the next doubling, even after a fixed invertible change of basis. It leaves open identities on the restricted set of realizable packets and identities relating different endpoints.

## Varying the earlier endpoints

The [archived cross-scale masks](../rule30-009-scaling/README.md) cancel to one black west bit after matching the actual settled edge values at lags 768 and 1536. A residual alone can be offset by its overlap. We checked those terms directly.

Write $A(p,k)=u(2p+2+2k,-2p+2k)$. For the triples $(m,n,p)=(196,580,2116)$ and $(324,1092,4164)$, all four equalities $A(k,k)=A(p,k)$ for $k=m,n$ hold. Moreover, the XOR of the four $A(p,k)$ is one. Hence the XOR of the four center bits $A(k,k)=c(4k+2)$ is one. At least one of the two earlier-endpoint pairs therefore has different center bits. The theorem `qualified_cross_scale` proves these statements directly from the official singleton rows, independently of the previous numerical mask-support calculation.

The exponents and lags of that example are fixed. For arbitrary onset $M$ and exponent period $d>0$, the missing step is to force an admissible choice beyond $M$ in the required progression whose combined residual **differs from its combined overlap**. An identity of the two-tick operator and a witness at these two lags do not establish this quantifier. The [parent study](../rule30-010/README.md) retains the stabilization, path pairing, and additive-rule controls.

## Reproduction

Run `bash studies/rule30-011/replay.sh /path/to/Rule30PrizeKit` in a checkout with the pinned Lean 4.35.0 toolchain and kit commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`. The module uses the official rule and row definitions. The script runs the official partial-claim checker, standalone kernel replay and a transitive axiom audit of all declarations in this module. The separate checkout replay used the same host and compiler. Earlier modules are preserved in Git and are not recompiled by this script. [Lean source](Strike.lean) · [Primary replay](evidence/primary.log) · [Separate checkout replay](evidence/independent.log)
