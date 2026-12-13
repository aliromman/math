# Solution to the Barequet–Madras–Peters problem on nonsquare minimum-area totally concave polyominoes

**Abstract.** For every integer $t\ge4$ we construct a minimum-area $t$-fold totally concave polyomino in a $(3t+4)\times(3t+2)$ rectangle. Its area is $6(t+1)^2-1$. A fixed collection of three-by-three tiles works at every order. A decreasing integer rank on occupied cells certifies connectivity.

## The nonsquare case

A polyomino is a finite nonempty collection of unit grid cells connected along shared sides. It is $t$-fold totally concave if each row and column of its bounding box has at least $t$ gaps between occupied runs. Barequet, Madras and Peters [1] proved the minimum area formula for $t\ge3$, constructed square minimizers and gave a $13\times11$ minimizer for $t=3$. They asked whether the nonsquare alternative in their Theorem 7 occurs for any larger $t$. The expanded paper [2, pp. 12, 23] asks the same question. The construction below realizes this alternative for all larger orders.

Put $u=t+1$. At $u=5$ the resulting 149 cells in a $16\times14$ rectangle are as follows.

~~~text
#####.##.#.###.#
.#.#.##.####.###
#.###.###..##..#
###.##.#.##.###.
.#.#.####.###.##
#.####..##..##.#
###.#.##.###.##.
.#.###.###.##.##
..#..##..##.##.#
#.###.###.##.##.
###.###.##.##.##
..##..##.##.##.#
##.###.##.##.##.
.###.##.##.##.##
~~~

## Construction and counts

Number the cells from the lower left by $0\le x\le3u$, $0\le y\le3u-2$. Write $x=3i+r$, $y=3j+s$ with $0\le r,s<3$. In block $(i,j)$ occupy the cell if bit $3s+r$ of the following integer is one, starting at bit zero. The box clips the rightmost blocks to one column and the top blocks to two rows.

| Block, in order of precedence | Mask |
| --- | --- |
| $i=u$ | 73 at $j=u-1$, otherwise 65 |
| $i=0$ | 286 at $j=0$, 303 at $j=1$, otherwise 378 |
| $j=u-1$ | 286 at $i=j$, 495 at $i=j-1$, otherwise 221 |
| Remaining blocks | 286 at $i=j$, 125 at $i=j+1$, 471 at $i=j-1$, otherwise 245 |

The ordinary tile 245 leaves empty precisely the cells with $x+y\equiv1\pmod3$. This gives staircases, joined along the diagonal and at the edges. Counting bits, the bottom two block rows each contribute $6u+1$, the next $u-3$ each contribute $6u+2$, and the clipped top contributes $4u+3$. The total is $6u^2-1$.

For clarity we give a finite check of the run counts and explain why it suffices. For $5\le u\le18$ scan the masks above along each row and column, starting with a zero immediately outside the box. Counting transitions from zero to one gives minimum and maximum both $u$ in each direction.

For $u>18$ shorten a line by one repeated block away from the diagonal and both ends. More precisely, for a horizontal line in block row $j$, if $j\ge9$ delete block $i=4$ and compare with row $j-1$ at size $u-1$. Otherwise delete block $i=u-4$ and compare with row $j$ there. For a vertical line in column $i$, if $i\ge9$ delete block $j=4$ and compare with column $i-1$, otherwise delete block $j=u-4$ and compare with column $i$. The local coordinate within the line's block row or column is unchanged. The mask rules give exactly these shorter lines. Each deletion removes one of several consecutive copies of a three-bit word containing both digits, so removes exactly one cyclic zero-to-one transition. Induction proves the run counts.

## Connectivity

Here is a way to reproduce a rank certificate without listing the offsets for each tile. For an occupied cell $p$ put $B(p)=12\max(i,j)$. Record its type $T(p)$ by $r,s$, the four distances $i,u-i,j,u-1-j$ each capped at two, and $i-j$ clipped to $[-3,3]$.

For each type $T$ other than the root $(1,0)$, collect all lists of pairs

$$
(B(q)-B(p),T(q))
$$

over occupied side-neighbors $q$ of a cell $p$ of type $T$, in the order right, left, up, down. It suffices to use $5\le u\le18$. Indeed sort $0,\min(i,j),\max(i,j),u$ and cap each of the three successive gaps at six, retaining the coordinate order. This preserves the type, the existence and types of all neighbors, and the change in the maximum coordinate at each step. The new size is still at least five and at most eighteen.

Start all offsets $D(T)$ at zero and keep the root offset zero. For each other type update simultaneously by the rule

$$
D_{\rm new}(T)=\max\left(D(T),\quad
1+\max_{\text{lists }E\text{ at }T}\min_{(b,V)\in E}(b+D(V))\right).
$$

This is a finite calculation using only the displayed masks. The 231 nonroot types give 292 distinct lists when counted separately by type. After 30 updates the largest offset is 23 and the next update changes none. At this fixed point each nonroot cell has an occupied neighbor of strictly smaller $B(p)+D(T(p))$. Every descending path must reach $(1,0)$, proving connectivity.

## Minimality

For any admissible polyomino of area $N$ in a $w\times h$ box with $w\ge h$, let $P=w+h$ and $d=w-h$. The number of shared sides is twice the area minus the total number of runs, hence at most $2N-uP$. Connectivity requires at least $N-1$, so $N\ge uP-1$. Each column has at least $t$ internal empty cells. The top and bottom rows add at least $t$ more each, giving $N+tw+2t\le wh$. Combining these bounds gives

$$
P(P-6t-4)\ge d^2+2td+8t-4.
$$

Thus $P\ge6t+5$. Equality would force $d\ge1$ by parity and then $6t+5\ge10t-3$, impossible. Consequently $P\ge6u$ and $N\ge6u^2-1$, attained by our construction.

Lean checks the masks using local prefix counts and rank offsets, proves the lower bound for all admissible polyominoes and verifies the nonsquare minimizer at every $t\ge4$. Discovered using GPT-6.2 Astra.

## References

1. G. Barequet, N. Madras and J. Peters. [On t-fold totally-concave polyominoes](https://cccg-wads-2025.eecs.yorku.ca/cccg-papers/34.pdf). *CCCG 2025*, 92–98, §3.3.
2. G. Barequet, N. Keren, N. Madras, J. Peters and A. Rivkin. [On t-fold totally-concave polyominoes](https://yorkspace.library.yorku.ca/bitstreams/7075605b-2c59-41b9-982e-fdd9c6065963/download). Preprint, 12 October 2025, pp. 12, 23.
