# Paul D. Hanna’s three signed-square sequences

For each integer $t$, the formal power series $A_t$ with constant coefficient 1 and
$$
2(A_t-1)=x\big((t+1)A_t(x)^2-(t-1)A_t(-x)^2\big)
$$
exists uniquely over the integers. Its coefficient of $x^n$ is odd exactly when $n+1$ is a power of 2. Three OEIS conjectures follow from the indicated choices of $t$. [Formal construction and proofs](../lean/OEISFamily.lean)

| Sequence | $t$ | Original equation for $A$ | First six coefficients |
| --- | ---: | --- | --- |
| [A368633](https://oeis.org/A368633) | 3 | $1+x(2A(x)^2-A(-x)^2)$ | 1, 1, 6, 13, 114, 290 |
| [A368634](https://oeis.org/A368634) | 2 | $1+x(3A(x)^2-A(-x)^2)/2$ | 1, 1, 4, 9, 52, 138 |
| [A368635](https://oeis.org/A368635) | 5 | $1+x(3A(x)^2-2A(-x)^2)$ | 1, 1, 10, 21, 310, 762 |

To see that the factor $1/2$ in the middle row causes no problem, write $S_n=\sum_{i=0}^n a_i a_{n-i}$. The same coefficient in $A(-x)^2$ is $(-1)^n S_n$. Thus $a_{n+1}=S_n$ for even $n$ and $a_{n+1}=t S_n$ for odd $n$. Starting from $a_0=1$, this defines every coefficient by integer operations on earlier terms. Conversely those terms satisfy the original equation at every degree, so the solution is unique.

In odd degree the summands of $S_n$ pair up in equal pairs. In even degree $2m$ the middle term contributes $a_m^2\equiv a_m\pmod2$. Every positive even index of $A_t$ is therefore even, and an index $2m+1$ has the parity of index $m$. The odd indices are obtained from zero by repeated application of $m\mapsto2m+1$, giving exactly $2^k-1$.

The full integer values computed by the coefficient recurrence matched all 601 published terms for each sequence. The source entries attribute the conjectures to Hanna in January 2024. Unmodified snapshots of the OEIS Foundation’s data accompany this note under CC BY-SA 4.0. [First table](https://oeis.org/A368633/b368633.txt) · [Second table](https://oeis.org/A368634/b368634.txt) · [Third table](https://oeis.org/A368635/b368635.txt) · [License](https://creativecommons.org/licenses/by-sa/4.0/)

| Local source | Pinned upstream revision |
| --- | --- |
| [A368633.seq](A368633.seq) | [593b1d0](https://github.com/oeis/oeisdata/blob/593b1d0b56071a0bcd42258aa9e3b537d3596dd9/seq/A368/A368633.seq) |
| [A368634.seq](A368634.seq) | [5711979](https://github.com/oeis/oeisdata/blob/571197984aeda7b8b680fe3a1f6a43f9898cd441/seq/A368/A368634.seq) |
| [A368635.seq](A368635.seq) | [5711979](https://github.com/oeis/oeisdata/blob/571197984aeda7b8b680fe3a1f6a43f9898cd441/seq/A368/A368635.seq) |
