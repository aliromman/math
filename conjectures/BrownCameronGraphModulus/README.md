# Proof of Brown and Cameron’s Conjecture 4.2 on the maximum modulus of independence roots of graphs

Brown and Cameron [1] conjectured an upper bound for the moduli of the zeros of an independence polynomial. We prove it by bounding every consecutive coefficient ratio. The three formulas in the conjecture have a common interpretation as the maximum of the product of the parts of a partition plus their number.

## The bound

Let $G$ be a simple graph on $n\ge 3$ vertices. Write $a_j$ for the number of independent sets of size $j$, and $\alpha$ for the maximum such size. Every complex zero $z$ of $I_G(x)=\sum_{j=0}^{\alpha}a_jx^j$ satisfies the following bound, with $k\ge 1$.

| Order | Upper bound for $\lvert z\rvert$ |
|---|---|
| $3k$ | $2\cdot 3^{k-1}+k$ |
| $3k+1$ | $3^k+k$ |
| $3k+2$ | $4\cdot 3^{k-1}+k+1$ |

Brown and Cameron obtained $3^{n/3}+n-1$ and gave examples attaining the proposed bounds for the ratio $a_{\alpha-1}/a_\alpha$. Their examples motivate a closer look at the sets that cannot be extended.

## Counting maximal sets

Let $F(N)$ be the maximum of $p_1\cdots p_r+r$ over partitions of $N$ into positive parts. We show that $a_j/a_{j+1}\le F(n-1)$ for $j<\alpha$. If $m_j$ counts the inclusion-maximal independent $j$-sets, deleting one vertex from a $(j+1)$-set gives

$$
a_j\le (j+1)a_{j+1}+m_j.
$$

Fix an independent set $S$ of size $\alpha$ and let $O=V(G)\setminus S$. A maximal independent set is determined by its intersection with $O$. It contains precisely those vertices of $S$ with no neighbor in that intersection. The empty intersection gives $S$ itself. Thus $m_j+1$ is at most the number of independent subsets of $O$.

We use a counting bound related to Zykov’s clique theorem [2]. In a graph on $m$ vertices with independence number at most $r$, the number of independent sets, including the empty set, is at most a product of $r$ positive integers of sum $m+r$. Indeed, choose a vertex $v$ belonging to as many independent sets as possible. Let $W$ consist of $v$ and its neighbors. The $D$ sets disjoint from $W$ correspond bijectively to those containing $v$, by adding $v$. At most $|W|D$ sets meet $W$, by the choice of $v$. Repeat outside $W$, where the independence number is at most $r-1$. Each step contributes a factor $|W|+1$. Once the graph is empty, pad the product with ones to reach $r$ factors.

If $a_{j+1}\ge 2$, apply this bound to $O$ with $r=\alpha$. The factors sum to $n$ and their product $P$ is at least $m_j+1$. Decreasing any factor greater than one by one retains at least half the product. Hence

$$
\frac{a_j}{a_{j+1}}\le\alpha+\frac{m_j}{2}\le F(n-1).
$$

If every factor is one, then $m_j=0$ and the partition of $n-1$ into ones gives $F(n-1)\ge n$.

If $a_{j+1}=1$, the subsets of $S$ force $j+1=\alpha$, and $S$ is unique of this size. Now $O$ has independence number at most $\alpha-1$. The same argument gives $\alpha-1$ factors of sum $n-1$, so $a_j\le\alpha+m_j\le(\alpha-1)+P\le F(n-1)$.

## From coefficients to roots

Put $R=F(n-1)$. The coefficients $b_j=a_jR^j$ of $I_G(Rx)$ are nondecreasing. In $(1-x)I_G(Rx)$ the coefficients preceding the leading term $-b_\alpha x^{\alpha+1}$ are nonnegative and sum to $b_\alpha$. For $|x|>1$ the leading term strictly dominates their combined contribution. Thus $|z|\le R$.

To evaluate $R$, merge each one into another part. The product rises by at least one, compensating for the loss of one part. Split any part $u\ge4$ into $2$ and $u-2$, since $2(u-2)\ge u$. Finally replace three twos by two threes, gaining at least one in the product. Only threes and at most two twos remain. The residue of $n-1$ determines the number of twos and gives the table.

Lean verifies the counting bound, the optimization and the root estimate for every such graph. OpenAI Codex assisted with the argument and formalization.

## References

1. J. I. Brown and B. Cameron. [Maximum modulus of independence roots of graphs and trees](https://doi.org/10.1007/s00373-020-02160-1). *Graphs and Combinatorics* **36** (2020), 877–894. See [preprint, Conjecture 4.2](https://arxiv.org/pdf/1812.09775v1#page=21).
2. D. R. Wood. [On the maximum number of cliques in a graph](https://doi.org/10.1007/s00373-007-0738-8). *Graphs and Combinatorics* **23** (2007), 337–352.
