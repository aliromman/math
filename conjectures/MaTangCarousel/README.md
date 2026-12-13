# Disproof of Ma and Tang’s Conjecture 5.2 on even-cycle homomorphism densities in tournaments

At directed triangle density $1/9$, Ma and Tang’s proposed lower bound for directed six-cycle density is $20215/1889568$, up to a vanishing error. Three transitive tournaments arranged in a directed triangle have the same triangle density and limiting six-cycle density $5/486$. The difference $775/1889568$ disproves Conjecture 5.2 of [1] at its first admissible length.

## The comparison value

For a tournament $T$, let $t(C_\ell,T)$ be the probability that $\ell$ independent uniform samples of vertices follow the arcs of a directed cycle, including the arc from the last vertex to the first. Sampling is with replacement. This is homomorphism density, so vertices in nonadjacent positions may coincide.

For $\ell\ge6$ with $\ell\equiv2\pmod4$, Ma and Tang conjectured an asymptotic minimum given by transitive arrangements of carousel blocks. For $0<z\le1$ take $\lfloor1/z\rfloor$ blocks of mass $z$ and a final block carrying the remaining mass. Write $M_j$ for the sum of these masses raised to the power $j$. At triangle density $M_3/8$, their conjecture requires

$$
t(C_\ell,T)\ge \alpha_\ell M_\ell-o(1),\qquad
\alpha_\ell=2^{-\ell}-2\sum_{k\ge0}((2k+1)\pi)^{-\ell},
$$

with error tending to zero as the tournament order grows.

Take $z=(9+\sqrt{69})/18$. There are two masses $z,1-z$, and $z(1-z)=1/27$. Hence $M_3=8/9$ and

$$
M_6=M_3^2-2(z(1-z))^3=\frac{15550}{19683}.
$$

The odd terms of $\zeta(6)=\pi^6/945$ sum to $(1-2^{-6})\pi^6/945=\pi^6/960$. Thus $\alpha_6=13/960$ and $\alpha_6 M_6=20215/1889568$.

## Reversing the roles of the blocks

Take three blocks of $m\ge1$ vertices. Orient arcs cyclically between the blocks and from lower to higher rank within each block. A cycle step either advances one block or stays in its block and increases rank. The number of advances is a positive multiple of three. A triangle must advance at every step. Its first block determines the other two, giving $t(C_3,T)=3/3^3=1/9$.

A six-cycle advances six times or three times. For each specified pattern there are three choices of starting block, hence probability $3/3^6$ for the block sequence. Six advances impose no further constraints. With three advances, classify the three steps that stay within a block by their runs around the cycle.

| Runs of stays | Patterns | Conditional probability given distinct ranks |
|---|---:|---:|
| $3$ | $6$ | $1/4!$ |
| $2+1$ | $12$ | $1/(3!\thinspace 2!)$ |
| $1+1+1$ | $2$ | $1/(2!)^3$ |

Indeed, six cyclic starting positions give a run of three, and there are two alternating patterns. The remaining $\binom63-8$ choices have runs of lengths two and one. A run of length $j$ requires $j+1$ ranks in increasing order. The runs use disjoint positions, so their internal orders are independent in a uniform permutation.

For finite $m$, breaking rank ties uniformly gives a uniform ordering and preserves every strict increase already present. The table therefore gives upper bounds. For $m\ge6$, the six ranks are distinct with probability at least $(1-5/m)^6$, so the bounds become exact in the limit. Consequently

$$
t(C_6,T)\le\frac3{3^6}\left(1+\frac6{24}+\frac{12}{12}+\frac28\right)=\frac5{486},
$$

with convergence to the right side as $m\to\infty$. The gap exceeds $1/2500$ for every $m$, contradicting the conjecture for arbitrarily large orders.

Lean checks the finite counts, limit, carousel constant and uniform separation. The argument supplies an upper bound on the minimum at triangle density $1/9$ without asserting optimality. OpenAI Codex assisted with the example and proof.

## Reference

1. J. Ma and T. Tang. [Minimizing cycles in tournaments and normalized q-norms](https://escholarship.org/uc/item/2rm2x1nm). *Combinatorial Theory* **2** (3) (2022), article 6, [equation (11) and Conjecture 5.2](https://arxiv.org/pdf/2011.14142#page=15).
