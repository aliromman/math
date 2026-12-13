# Disproof of Brown and Mol’s conjecture on uniqueness of node-reliability fixed points in graphs with two or more cut vertices

Retain the vertices of a finite simple graph $G$ independently with probability $p$. Its node reliability $R_G(p)$ is the probability that they induce a nonempty connected graph. Brown and Mol [1] proved that $R_G(p)=p$ has an interior solution for every connected graph with at least two cut vertices. They conjectured uniqueness for graphs with at least two cut vertices. We give a connected example on 36 vertices with at least three solutions and show that their number is unbounded.

## A path of cliques

Replace the vertices of a path by nonempty cliques, called layers. Join all pairs of vertices in consecutive layers and add no other edges. Call a layer occupied if at least one of its vertices survives. The surviving graph is connected and nonempty exactly when the occupied layers form one nonempty interval.

Take layer sizes

$$
1,\ 1,\ 5,\ 5,\ 5,\ 5,\ 8,\ 4,\ 1,\ 1.
$$

The second and ninth layers each consist of a cut vertex. To compute reliability, scan the layers from left to right. For prefixes with at most one occupied interval, let $E,A,F$ be the probabilities that the interval is empty, reaches the current layer, or has already ended. Start at $(1,0,0)$. A layer of size $w$ is empty with probability $e=(1-p)^w$, so the update is

$$
(E,A,F)\longmapsto (Ee,\ (E+A)(1-e),\ (A+F)e).
$$

An occupied layer after a finished interval would disconnect the graph, so its probability is discarded. At the end $R_G(p)=A+F$. Rational evaluation gives the following signs, with values rounded to six places.

| $p$ | $1/8$ | $1/4$ | $1/3$ | $1/2$ |
|---|---:|---:|---:|---:|
| $R_G(p)-p$ | $+0.097511$ | $-0.003132$ | $+0.002013$ | $-0.021785$ |

Since reliability is a polynomial, each successive pair of arguments brackets a distinct fixed point.

## Arbitrarily many crossings

For every nonnegative integer $t$ we construct a connected graph with at least two cut vertices and at least $t$ distinct fixed points in $(0,1)$. The idea is to separate two large layers by two smaller ones. When both large layers are likely to be occupied, connectivity requires two further successes. As $p$ increases, the smaller layers fill in before the next large layer becomes active.

Put $n=3t+4$ and $B=2^n+2$. Start with a layer of size $B^{64\cdot16^t}$. For $j=0,\ldots,t-1$, set $q=16^{t-1-j}$ and append the triple

$$
B^{4q},\quad B^{4q},\quad B^{32q}.
$$

Finish with three singleton layers. The first two of these singletons are cut vertices.

A layer of size $w$ has occupancy probability at most $wp$ by the union bound, and empty probability at most $1/(1+wp)$ since $(1-p)^{-w}\ge1+wp$. Fix a triple.

**At $p=B^{-12q}$**, the initial layer and the final layer of this triple both have size at least $B^{32q}$. Each has empty probability at most $B^{-20q}\le p/B$. If both are occupied, any connected pattern requires the intervening pair of size-$B^{4q}$ layers to be occupied. By independence this has probability at most $(pB^{4q})^2=B^{-16q}\le p/B$. Thus every connected pattern has probability at most $p/B$. There are at most $2^n<B$ patterns, so $R_G(p)<p$.

**At $p=B^{-3q}$**, require every layer through this triple to be occupied and all later layers to be empty. The former have size at least $B^{3q+1}$. The latter have size at most $B^{3q-1}$, since the next triple, if present, has largest exponent $32q/16=2q$. Each requirement holds with probability at least $1-1/B\ge1/2$. This one connected pattern therefore gives $R_G(p)\ge 2^{-n}>p$.

The intervals $(B^{-12q},B^{-3q})$ are disjoint because consecutive values of $q$ decrease by a factor of 16. Each contains a fixed point.

Brown’s earlier unboundedness theorem [2] concerns intervals of decrease and inflection points. Here the signs compare the reliability curve directly with the diagonal. Lean checks the four rational signs by summing over occupied intervals, the cut vertices, and the unbounded family. OpenAI Codex assisted with both constructions and the proofs.

## References

1. J. I. Brown and L. Mol. [The shape of node reliability](https://doi.org/10.1016/j.dam.2017.11.035). *Discrete Applied Mathematics* **238** (2018), 41–55. See the [conjecture after Corollary 4.2](https://arxiv.org/pdf/1703.10573#page=16).
2. J. Brown. [Maximal intervals of decrease and inflection points for node reliability](https://doi.org/10.1016/j.dam.2022.02.002). *Discrete Applied Mathematics* **313** (2022), 40–44.
