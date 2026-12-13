# Disproof of Savchenko’s conjecture on minimum cycle counts in tournaments of bounded diameter

A single vertex moved from the end of a tournament to its middle reduces the number of directed four-cycles from 68 to 67 without changing the diameter. A second example reduces the five-cycle count from 44 to 42. These examples refute the proposed lower bound in Savchenko’s Conjecture 1 [2].

## The proposed minimizer

For $n\ge4$ and $3\le d<n$, arrange $d+1$ nonempty blocks in a line. Orient each block transitively. Every block beats its immediate successor, and between blocks farther apart every arc points toward the earlier block. In Savchenko’s $T_{d,n}$ the interior blocks are singletons, and the end sizes are the floor and ceiling of $(n-d+1)/2$.

Savchenko [1, 2] conjectured that among tournaments on $n$ vertices with all directed distances at most $d$, this model minimizes the number of simple directed $k$-cycles for each $3\le k\le n$. We count cycles up to rotation.

The following table specifies only the first, middle and last sizes. All other blocks have one vertex.

| $(n,d)$ | Length | Model sizes | Count | Competing sizes | Count |
|---|---:|---|---:|---|---:|
| $(22,8)$ | $4$ | $(7,1,8)$ | $68$ | $(7,2,7)$ | $67$ |
| $(18,10)$ | $5$ | $(4,1,5)$ | $44$ | $(4,2,4)$ | $42$ |

Each diameter is exactly $d$. Going forward from the first block to the last requires $d$ arcs and takes exactly that many. A backward step between adjacent blocks can be made in two arcs around a triangle of three consecutive blocks. Larger backward steps are direct. Within a block one can use a triangle of blocks to reach any other vertex in three arcs.

## Counting short cycles

Contract each consecutive run of a cycle within one block. The resulting closed walk on blocks has length at least three, since internal orders are transitive and opposite arcs are impossible. If a block occurred twice, splitting the walk there would give two closed walks of length at least three each. Thus for lengths four and five the blocks are distinct after contraction. Starting with the least block, the walk must advance one block at a time until it returns, since every other backward step would revisit a block. Within each run the selected vertices have a unique increasing order.

No run of $k$ consecutive blocks in the table contains two of the three designated blocks. Their effects can therefore be added separately. With all blocks singletons the count is $d+2-k$.

For $k=4$ an end block of size $t$ contributes an increase of

$$
(t-1)+\binom t2.
$$

The terms count extra choices on four and three consecutive blocks. The model thus has $6+27+35=68$ cycles. Shrinking the last block to seven removes eight. Doubling the middle block adds four choices on four blocks and three on three blocks, giving 67.

For $k=5$ the increase at one end is

$$
(t-1)+\binom t2+\binom t3.
$$

The model has $7+13+24=44$ cycles. Shrinking the last block removes eleven. Doubling the middle block adds five choices on five blocks and four on four blocks, giving 42.

Lean counts cycles independently by fixing the least vertex first and extending through unused vertices. It verifies all four counts and both competitors’ exact diameters. These examples refute the inequality itself and do not address the separate equality condition in its restricted range. OpenAI Codex assisted with the examples and formal proof.

## References

1. S. V. Savchenko. [Non-critical vertices and long circuits in strong tournaments of order n and diameter d](https://doi.org/10.1002/jgt.20615). *Journal of Graph Theory* **70** (2012), 361–383.
2. S. V. Savchenko. [Moon-type theorems on circuits in strongly connected tournaments of order N and diameter D](https://arxiv.org/pdf/2311.13377#page=3). arXiv:2311.13377 (2023), Conjecture 1, pp. 2–3.
