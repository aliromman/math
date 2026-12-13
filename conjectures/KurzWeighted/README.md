# Proof of Kurz’s Conjecture 8 on Banzhaf approximation in weighted voting games

For every weighted voting game on $n\ge2$ voters, the normalized Banzhaf vector $p$ satisfies

$$
\left\lVert p-\frac{(2,\ldots,2,1)}{2n-1}\right\rVert_1\ge\frac1{18n}.
$$

This proves Kurz’s Conjecture 8 [1]. In fact the same bound holds for every complete simple game. Equal weights give the uniform vector, at distance $2(n-1)/(n(2n-1))$, so the order $1/n$ is optimal. Kurz and Napel [2] gave weighted examples with distance asymptotic to $1/(2n)$.

## Swaps and swing counts

A simple game is a monotone rule $f$ on coalitions with values zero and one, with the empty coalition losing and the full coalition winning. A voter $i$ can replace $j$ if substituting $i$ for $j$ in any winning coalition containing $j$ but not $i$ preserves the win. A game is complete if every pair is comparable in this sense. For nonnegative real weights $w_i$ and quota $0<q\le\sum_i w_i$, the rule declaring a win at weight at least $q$ is complete, since the heavier voter can replace the lighter one.

Write $b_i$ for the number of losing coalitions that win upon adding $i$, and $T=\sum_i b_i$. A chain from the empty coalition to the full one contains a swing, so $T>0$ and $p_i=b_i/T$. Call the last voter $d$ distinguished and all others ordinary. Put

$$
A=\frac{T}{2n-1},\qquad D=\sum_{i\ne d}|b_i-2A|,\qquad e=D+|b_d-A|.
$$

The distance in the theorem is $e/T$.

Measure the distance between two rules by the number of coalitions on which they differ. Swapping voters $i,j$ in a complete rule changes exactly $|b_i-b_j|$ outcomes. Indeed, for each $S$ containing neither voter the contribution to $b_i-b_j$ is

$$
2\big(f(S\cup\lbrace i\rbrace)-f(S\cup\lbrace j\rbrace)\big).
$$

All nonzero differences have the same sign by comparability. Each changes two outcomes under the swap.

It follows that any permutation of the ordinary voters changes at most $2D$ outcomes. Choose a moved voter $i$ maximizing $|b_i-2A|$ among moved voters. Factoring off the transposition of $i$ with its image leaves a permutation fixing $i$, and the transposition costs at most $2|b_i-2A|$. Repeat. The triangle inequality applies because relabelling both rules preserves distance, and each voter is charged at most once.

## A symmetric rule

Let $g$ take the majority decision over all ordinary permutations of $f$, counting a tie as a win. This is monotone and symmetric in the ordinary voters. Wherever $g$ and $f$ differ, at least half the permutations disagree with $f$. Averaging the distance bound shows that $g$ changes at most $4D$ outcomes. Each swing count changes by at most $4D$, since it equals the number of winning coalitions containing the voter minus the number excluding the voter.

In $g$, either $d$ has no swing or $d$ can replace every ordinary voter. Indeed, given a swing for $d$ at some size $k$, every set of $k$ ordinary voters loses and wins upon adding $d$. With fewer than $k$ ordinary voters, adding another ordinary voter still loses. With at least $k$, adding $d$ wins.

If $d$ has no swing in $g$, then $A\le |b_d-A|+4D$. Otherwise the new swing count of $d$ is at least that of any ordinary voter $i$, by the same pairwise difference identity. Hence $b_i-b_d\le8D$ and

$$
A=2A-A\le |2A-b_i|+8D+|b_d-A|\le e+8D.
$$

In either case $A\le9e$. Division by $T$ gives the bound $1/[9(2n-1)]\ge1/(18n)$.

Lean verifies the complete-game bound and the weighted specialization. The formal complete-rule theorem also covers constant monotone rules, assigning zero normalized entries when $T=0$. In that case the distance is one because the target entries sum to one. Discovered using GPT-6.2 Astra.

## References

1. S. Kurz. [Ready for the design of voting rules?](https://eref.uni-bayreuth.de/id/eprint/10040/). *Homo Oeconomicus* **32** (2015), 117–129, Conjecture 8. See also [preprint, Conjecture 15](https://arxiv.org/pdf/1405.0823#page=6).
2. S. Kurz and S. Napel. [Heuristic and exact solutions to the inverse power index problem for small voting bodies](https://doi.org/10.1007/s10479-012-1293-0). *Annals of Operations Research* **215** (2014), 137–163, [preprint, §5.3 and Appendix B](https://arxiv.org/pdf/1202.6245#page=16).
