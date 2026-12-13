# Proof of Kurz and Napel’s conjecture on a voter with half the Banzhaf power of each other voter

For every $n\ge6$ there is a simple voting game with normalized Banzhaf vector

$$
\frac{(2,\ldots,2,1)}{2n-1}.
$$

Kurz and Napel [1] verified the cases $6\le n\le18$ and conjectured existence beyond that range. Kurz [2] restated the conjecture for all $n\ge6$. The construction below adds two ordinary voters at a time. It preserves the desired power ratio provided the number of losing coalitions is six times the last voter’s swing count.

## Adding a pair of voters

A simple game declares each coalition winning or losing. The empty coalition loses, the full coalition wins, and every superset of a winner wins. A swing for voter $i$ is a losing coalition that wins upon adding $i$. Let $b_i$ count these swings. The normalized Banzhaf index is $b_i/\sum_j b_j$.

Suppose the game has $L$ losing coalitions. Add two voters and declare a coalition winning if its old members win or it includes both new voters. Every old losing coalition has three losing extensions. Every swing of an old voter likewise has three extensions. For a new voter, a swing consists of the other new voter and any old losing coalition. Hence

$$
L'=3L,\qquad b_i'=3b_i\ \text{for old voters},\qquad b_i'=L\ \text{for new voters}.
$$

If the old swing counts are $2t$ for ordinary voters and $t$ for the exceptional voter, with $L=6t$, then the new counts are $6t$ and $3t$ respectively, with $L'=6(3t)$. The operation can therefore be repeated indefinitely.

## Five initial games

Partition the ordinary voters into three groups of the indicated sizes. For each coalition record the three group counts followed by a digit indicating whether the exceptional voter is present. In the table, each four-digit string represents a tuple. A coalition loses if its tuple is coordinatewise at most one of the listed tuples. These rules are downward closed, include the empty coalition among the losers and exclude the full coalition.

| $n$ | Group sizes | Maximal losing tuples |
|---:|---|---|
| 6 | $(1,2,2)$ | 0020, 1100, 0011, 0101 |
| 7 | $(3,3,0)$ | 0200, 2000, 0101, 1001 |
| 8 | $(2,2,3)$ | 0130, 2010, 1111 |
| 9 | $(1,3,4)$ | 0040, 0130, 1210, 1300, 0121, 0211, 1021, 1111 |
| 10 | $(2,3,4)$ | 1030, 1120, 2020, 2110, 0041, 0221, 1021, 1111, 2011, 2301 |

If voter $i$ belongs to $d_i$ losing coalitions, pairing each with its deletion of $i$ gives $b_i=L-2d_i$. For a direct count let the four group sizes be $s_1,s_2,s_3,1$. A losing tuple $u$ contributes $\prod_{j=1}^4\binom{s_j}{u_j}$ to $L$, with $s_4=1$. Its contribution to $d_i$ for a voter in group $j$ is that product times $u_j/s_j$. Summing once per distinct losing tuple gives

| $n$ | $L$ | Ordinary $d_i$ | Exceptional $d_i$ | Ordinary $b_i$ | Exceptional $b_i$ |
|---:|---:|---:|---:|---:|---:|
| 6 | 14 | 3 | 5 | 8 | 4 |
| 7 | 20 | 4 | 7 | 12 | 6 |
| 8 | 88 | 28 | 36 | 32 | 16 |
| 9 | 204 | 68 | 85 | 68 | 34 |
| 10 | 372 | 124 | 155 | 124 | 62 |

The last two rows satisfy $L=6t$ and cover the two parities by repeated extension. Relabel the exceptional voter last. The total swing count is $(2n-1)t$, giving the claimed vector.

Lean checks all five finite games, the extension and normalization. The construction is for simple games without a weightedness requirement. Discovered using GPT-6.2 Astra.

## References

1. S. Kurz and S. Napel. [Heuristic and exact solutions to the inverse power index problem for small voting bodies](https://doi.org/10.1007/s10479-012-1293-0). *Annals of Operations Research* **215** (2014), 137–163, [preprint, §5.3](https://arxiv.org/pdf/1202.6245#page=15).
2. S. Kurz. [Ready for the design of voting rules?](https://eref.uni-bayreuth.de/id/eprint/10040/). *Homo Oeconomicus* **32** (2015), 117–129, Conjecture 9. See also [preprint, Conjecture 16](https://arxiv.org/pdf/1405.0823#page=6).
