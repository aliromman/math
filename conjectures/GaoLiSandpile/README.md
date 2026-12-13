# Disproof of Li’s Odd Biconnected Graphs Conjecture on sandpile identities

Li [1] conjectured that the only biconnected graphs of odd order whose maximal stable configuration is the sandpile identity for every sink are odd cycles and complete graphs. We construct a counterexample of order $3d$ for every odd $d\ge5$. The smallest member has 15 vertices. The construction extends the rings of diamonds in Gao and Li [2], who posed the conjecture as Question 3.5.

## A ring of three blocks

Take three copies of $K_d$, with $d\ge3$. Delete one edge $u_i v_i$ in each copy and add $v_i u_{i+1}$, with indices modulo three. Each block has $h=d-2$ interior vertices, in addition to its two terminals. Every vertex has degree $h+1$.

In each block travel from $u_i$ through all its interiors to $v_i$, then cross to the next block. This gives a spanning cycle, so deleting any vertex leaves a connected graph. For odd $d\ge5$ the order $3d$ is odd, the degree is at least four, and $u_i,v_i$ are nonadjacent. Thus neither of the conjectured alternatives applies.

## An integral potential for every sink

Fix a sink $s$. A nonsink vertex with at least its degree in chips may send one chip to each neighbor. Chips sent to the sink disappear. The maximal stable configuration $c$ has $h$ chips at every nonsink. It is recurrent, since one can obtain it from any stable configuration by adding the missing chips without any firings.

A recurrent configuration is the identity precisely when it belongs to the integer image of the reduced Laplacian [2]. Thus we need an integer function $f$ with $f(s)=0$ and

$$
(h+1)f(w)-\sum_{z\sim w}f(z)=h\qquad(w\ne s).
$$

Symmetry reduces the problem to two cases. Rotate the sink’s block to position zero. For a terminal sink, reflect the ring if necessary to make $s=u_0$. For an interior sink, all other interiors of its block are interchangeable. Write $x=h(d+4)$. Each triple in the table gives the values $(U_i,M_i,V_i)$ at $u_i$, each nonsink interior, and $v_i$. The interior sink itself always receives zero.

| Block | Terminal sink | Interior sink |
|---|---|---|
| $0$ | $(0,2d-2,3d-2)$ | $(4h,3h,4h)$ |
| $1$ | $(d^2,d^2+d-2,d^2+d-2)$ | $(x,x+d-1,x+d)$ |
| $2$ | $(d^2,d^2-2,d^2-d-2)$ | $(x+d,x+d-1,x)$ |

For a direct check let $S_i=hM_i$ except that $S_0=(h-1)M_0$ for an interior sink. This is the sum over all interiors of block $i$. A terminal sees those interiors and one outside terminal. An interior sees both terminals and every other interior. The three Laplacian entries are therefore

$$
(h+1)U_i-S_i-V_{i-1},\quad
dM_i-S_i-U_i-V_i,\quad
(h+1)V_i-S_i-U_{i+1}.
$$

Substituting the table and $d=h+2$ gives $h$ in every nonsink position. For example, in block zero with an interior sink the middle entry, when present, is $3h(d-h+1)-8h=h$. This proves the identity property for all $d\ge3$.

Lean verifies the potential for every sink and the graph hypotheses for the odd family. Its algebraic identity also covers $h=0$, where the graph is three disjoint edges and lies outside the biconnected setting. OpenAI Codex assisted with the construction, potentials and formal proof.

## References

1. R. Li. [Compatible recurrent identities of the sandpile group and maximal stable configurations](https://math.mit.edu/research/highschool/primes/materials/2019/conf/5-1-Li.pdf#page=29). MIT PRIMES conference presentation (2019), slide 16.
2. Y. Gao and R. Li. [Compatible recurrent identities of the sandpile group and maximal stable configurations](https://doi.org/10.1016/j.dam.2020.08.028). *Discrete Applied Mathematics* **288** (2021), 123–137. See [preprint, Example 3.1 and Question 3.5](https://arxiv.org/pdf/2008.10079).
