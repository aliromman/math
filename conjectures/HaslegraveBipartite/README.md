# Solution to Haslegrave’s Question 1 on difference and sum indices of bipartite graphs

Haslegrave [1] asked whether the gap between the difference index of a bipartite graph and half its sum index, rounded up, can be arbitrarily large. We construct connected bipartite graphs with consecutive indices. A volume estimate for balls in the graph gives the sharp lower bound on the difference index.

For an injective integer labelling $f$ of the vertices of a finite simple graph $G$, count the distinct values of $|f(u)-f(v)|$ over edges $uv$. The least possible count is $\operatorname{dif}(G)$. Minimizing the number of distinct edge sums $f(u)+f(v)$ instead gives $\operatorname{sum}(G)$.

**Theorem.** For every integer $d\ge1$ there is a connected bipartite graph $G$ with

$$
\operatorname{dif}(G)=d,\qquad \operatorname{sum}(G)=d+1.
$$

Consequently $\operatorname{dif}(G)-\lceil\operatorname{sum}(G)/2\rceil=\lfloor(d-1)/2\rfloor$.

## Construction

Put $B=(4d+1)^{d-1}+2$. Take two copies of the integers from $0$ through $B^d$, with vertices $L_x$ and $R_x$. Join $L_x$ to $R_y$ precisely when

$$
y-x\in\lbrace 0,1,B,\ldots,B^{d-1}\rbrace.
$$

The shifts zero and one alone give a path through all vertices, starting at $R_0,L_0,R_1,L_1,\ldots$.

Give $L_x$ label $x$ and $R_y$ label $-y-1$. Each shift produces a single edge sum, and all $d+1$ shifts occur at $L_0$. Its neighbors must have distinct labels under any labelling, so the sum index is exactly $d+1$.

For differences, use $2x$ and $2y-1$, respectively. The two parities ensure injectivity. Shifts zero and one now give the same absolute difference, namely one. Each remaining shift contributes one more value. Thus $d$ differences suffice.

## Counting displacements

Suppose a labelling uses $k$ differences. Along a walk of length at most $r$, each step adds or subtracts one of these differences. The change in label is an integer linear combination with coefficients in $[-r,r]$. By injectivity, a ball of radius $r$ contains at most $(2r+1)^k$ vertices. Harrington and coauthors [2] used signed counts of this kind for spheres in trees.

In our graph one can move from $L_x$ to $L_{x+B^i}$ in two steps via $R_{x+B^i}$ whenever the endpoint is in range and $0\le i<d$. The expansion in base $B$ of each $x<B^d$ uses at most $d(B-1)$ such increments from zero. Thus the ball of radius $2dB$ around $L_0$ contains at least $B^d$ vertices. If $k\le d-1$, we obtain

$$
B^d\le(4dB+1)^k\le(4d+1)^{d-1}B^{d-1}<B^d.
$$

This contradiction proves the theorem.

Lean verifies the exact indices and the unbounded gap, including connectivity and both labellings. OpenAI Codex assisted with the construction, counting argument and formal proof.

## References

1. J. Haslegrave. [Sum index, difference index and exclusive sum number of graphs](https://doi.org/10.1007/s00373-023-02624-0). *Graphs and Combinatorics* **39** (2023), article 32, Question 1. See also [preprint, Question 5.1](https://arxiv.org/abs/2104.06959).
2. J. Harrington, E. Henninger-Voss, K. Karhadkar, E. Robinson and T. W. H. Wong. [Sum index and difference index of graphs](https://doi.org/10.1016/j.dam.2022.10.020). *Discrete Applied Mathematics* **325** (2023), 262–283, [preprint, §3.3](https://arxiv.org/pdf/2008.09265#page=28).
