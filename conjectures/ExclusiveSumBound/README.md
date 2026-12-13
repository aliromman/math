# Solution to Haslegrave’s Question 3 on exclusive sum numbers and bounded sum index

An injective integer labelling of a graph may give an edge and a nonedge the same sum. We show how to distinguish them by appending one ternary digit for each edge sum. This gives an explicit upper bound for the exclusive sum number and answers Haslegrave’s Question 3 in the negative.

## Two kinds of sum labelling

The **sum index** of a finite simple graph $G$ is the minimum number of distinct sums $f(x)+f(y)$ on edges $xy$, over all injective maps $f:V(G)\to\mathbb Z$. In the characterization of Haslegrave [1, Proposition 1], the **exclusive sum number** is the least size of a set $T$ of positive integers for which an injective positive integer labelling $g$ satisfies

$$
xy\in E(G)\quad\Longleftrightarrow\quad g(x)+g(y)\in T
$$

for every pair of distinct vertices.

**Theorem.** A graph of sum index $s\ge1$ has exclusive sum number at most $s\thinspace 3^{s-1}$. For $s=0$ the exclusive sum number is zero. In particular, bounded sum index forces bounded exclusive sum number.

## Proof

An edgeless graph admits $T=\varnothing$. Otherwise choose an optimal labelling $f$ and translate all its labels by the same integer to make them positive. This shifts all edge sums by the same amount. List the resulting sums as $a_0,\ldots,a_{s-1}$.

For a fixed sum $a_i$, each vertex has at most one possible partner because the partner’s label is determined. It therefore suffices to remember whether that partner is a neighbor. Put $\epsilon_i(x)=1$ if $x$ is incident to an edge of sum $a_i$, and zero otherwise. Define

$$
g(x)=3^s f(x)+\sum_{i=0}^{s-1}\epsilon_i(x)3^i.
$$

Division by $3^s$ recovers $f(x)$ as the quotient, so $g$ is injective. The digits of two such remainders add without carries, even into the quotient.

For each $i$ put into $T$ all numbers

$$
3^s a_i+\sum_{j=0}^{s-1}d_j3^j,\qquad
d_j\in\lbrace0,1,2\rbrace,\quad d_i=2.
$$

Every edge of old sum $a_i$ has digit one at position $i$ at both ends, so its new sum belongs to $T$. Conversely, membership in the block for $a_i$ implies $f(x)+f(y)=a_i$ and $\epsilon_i(x)=1$. Thus $x$ has a neighbor $z$ with $f(x)+f(z)=a_i$. Cancellation gives $f(y)=f(z)$, so $y=z$ and $xy$ is an edge.

Each of the $s$ blocks has one prescribed digit and $s-1$ free digits. This gives the claimed bound.

Lean verifies the ternary arithmetic, both directions of the adjacency criterion and the uniform bound over finite simple graphs. OpenAI Codex assisted with the encoding and formal proof.

## Reference

1. J. Haslegrave. [Sum index, difference index and exclusive sum number of graphs](https://doi.org/10.1007/s00373-023-02624-0). *Graphs and Combinatorics* **39** (2023), article 32, Proposition 1 and Question 3. See also [preprint, Question 5.4](https://arxiv.org/abs/2104.06959).
