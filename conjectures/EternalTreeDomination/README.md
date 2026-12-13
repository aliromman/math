# Proof of an arbitrary eternal-domination gap for Clow and van Bommel’s Conjecture 8.2

The path formulas of Cox, Meger and Messinger [1] already contradict Clow and van Bommel’s Conjecture 8.2 [2] at every odd range greater than two. We show that the discrepancy can be arbitrarily large even at range three. For every positive integer $t$ we construct a tree $T$ with

$$
\gamma_3(T)=\gamma^\infty_{\mathrm{all},3}(T)=t,\qquad \gamma_1(T)=2t.
$$

## Static and mobile guards

The domination number at distance $k$ $\gamma_k$ is the least number of stationary guards needed to place every vertex within distance $k$ of a guard. For eternal domination, fix an initial placement that admits a response sequence to every finite list of vertex attacks. After each attack all guards may move up to $k$ edges and at least one must reach the attacked vertex. Guards may share vertices. Write $\gamma^\infty_{\mathrm{all},k}$ for the minimum number of guards. A single attack at an arbitrary vertex shows that the initial placement must dominate at range $k$.

Clow and van Bommel conjectured that for any finite tree and integer $k>2$,

$$
\gamma_k=\gamma^\infty_{\mathrm{all},k}
\quad\Longrightarrow\quad
\gamma^\infty_{\mathrm{all},k}=\gamma_{\lfloor k/2\rfloor}.
$$

On the path $P_{2h+2}$, a guard can travel between any two vertices in $2h+1$ steps. No single vertex is within $h$ steps of both ends, while the two ends together cover the path at that range. Thus for every $h\ge0$,

$$
\gamma_{2h+1}=\gamma^\infty_{\mathrm{all},2h+1}=1,\qquad \gamma_h=2.
$$

The conjecture fails for $h\ge1$, starting with $P_4$.

## A gap of any prescribed size

Begin with any tree on $t$ vertices. At each original vertex $A$, attach four new vertices $U,V,B,C$ by the edges $AU,UV,UB,VC$. The five vertices form one block, connected to the rest only through $A$. Attaching each such subtree at a single vertex preserves the tree property.

Each block has diameter three. Station one guard in each block. On an attack, move the guard of that block to the attacked vertex and leave all others fixed. This gives one strategy depending only on past and current attacks. Every vertex outside the block is at distance at least four from $C$, so every range-three dominating placement needs at least one guard in each block. This proves both range-three equalities.

At range one the closed neighborhoods of $B$ and $C$ are $\lbrace B,U\rbrace$ and $\lbrace C,V\rbrace$. All $2t$ such pairs are disjoint. Thus at least $2t$ guards are necessary. Placing them at all the vertices $U$ and $V$ also covers each $A$, proving sufficiency.

Lean checks both online strategies, their implication for finite attack lists, the path values and the exact counts for the block construction. The unbounded-gap theorem uses a path as its starting tree. OpenAI Codex assisted with the obstruction, construction and formal proof.

## References

1. D. Cox, E. Meger and M. E. Messinger. [Eternal distance-k domination on graphs](https://doi.org/10.1007/s44007-023-00044-3). *La Matematica* **2** (2023), 283–302, Theorem 2.
2. A. Clow and C. van Bommel. [Eternal distance-2 domination in trees](https://doi.org/10.61091/ars163-03). *Ars Combinatoria* **163** (2025), 29–49, §8, Conjecture 8.2.
