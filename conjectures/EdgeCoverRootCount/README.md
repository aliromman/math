# Proof of Alikhani’s Conjecture 5 on the minimum degree and the number of distinct edge-cover roots

An edge cover of a finite simple graph $G$ is a set of edges incident with every vertex. Let

$$
P(x)=\sum_{S\ \mathrm{an\ edge\ cover}}x^{|S|}.
$$

**Theorem.** The number of distinct complex roots of $P$ is at least the minimum degree $\delta(G)$.

This is Conjecture 5 of Alikhani [1], attributed there to Akbari and Oboudi. The triangle gives equality. Its polynomial $3x^2+x^3$ has just the two roots $0$ and $-3$.

## Proof

Write $d=\delta(G)$ and $m=|E(G)|$. The assertion is vacuous for $d=0$, including the graph with no vertices under the convention $\delta(\varnothing)=0$. Suppose $d>0$.

The highest $d$ coefficients of $P$ agree with those of $(1+x)^m$. Indeed, any set of edges that misses a vertex omits at least $d$ edges. Thus, as in Akbari and Oboudi [2, proof of Theorem 19],

$$
P(x)=(1+x)^m-B(x),\qquad \deg B\le m-d,
$$

where $B$ counts the edge sets that fail to cover the graph. In particular $B(0)=1$ and $\deg P=m$.

To detect repeated roots, apply a first-order differential operator that kills the binomial term. We get

$$
Q=(1+x)P'-mP=mB-(1+x)B'.
$$

If $B$ has degree $b$, the leading coefficient of $Q$ is $m-b$ times that of $B$. Thus $Q\ne0$ and $\deg Q=b$. On the other hand, a root of $P$ of multiplicity $r$ is a root of $Q$ of multiplicity at least $r-1$ when $r>1$. If $P$ has $t$ distinct roots, the sum of these lower bounds is $m-t$. Hence

$$
m-t\le b\le m-d,
$$

as claimed.

Lean checks the edge-set decomposition and the multiplicity bound over $\mathbb C$. It counts each root once. If an isolated vertex makes $P$ the zero polynomial, the formal root list is empty and the minimum degree is zero. OpenAI Codex assisted with the differential argument and the formal proof.

## References

1. S. Alikhani. [Graphs whose certain polynomials have few distinct roots](https://doi.org/10.1155/2013/195818). *International Scholarly Research Notices* (2013), article 195818, Conjecture 5.
2. S. Akbari and M. R. Oboudi. [On the edge cover polynomial of a graph](https://doi.org/10.1016/j.ejc.2012.05.005). *European Journal of Combinatorics* **34** (2013), 297–321.
