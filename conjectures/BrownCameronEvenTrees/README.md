# Proof of Brown and Cameron’s Conjecture 4.4 on the maximum modulus of independence roots of even-order trees

For a tree on $2k$ vertices, $k\ge3$, every complex zero $z$ of its independence polynomial satisfies

$$
|z|\le 2^{k-2}+k+1.
$$

Brown and Cameron [1] proved the bound $2^{k-1}+k$ and conjectured the improvement above. Their examples attain the new bound for the ratio of the two highest coefficients. We bound every consecutive coefficient ratio by counting the independent sets that cannot be extended.

## Maximal independent sets

Let $a_j$ count independent sets of size $j$ in $T$, let $m_j$ count those maximal under inclusion, and fix a maximum independent set $S$ of size $\alpha$. The polynomial is $I_T(x)=\sum_{j=0}^\alpha a_jx^j$. Every nonmaximal independent $j$-set is obtained by deleting one vertex from some independent $(j+1)$-set. Thus for $j<\alpha$,

$$
a_j\le(j+1)a_{j+1}+m_j.
$$

Put $O=V(T)\setminus S$. Each maximal independent set $U$ is determined by $B=U\cap O$. It contains exactly the vertices of $S$ with no neighbor in $B$. The empty choice gives $S$ itself, so $m_j\le2^{2k-\alpha}-1$.

The two color classes of $T$ give $\alpha\ge k$. Write $R=2^{k-2}+k+1$.

**If $\alpha\ge k+2$**, then

$$
\frac{a_j}{a_{j+1}}\le\alpha+2^{2k-\alpha}-1\le R,
$$

since $a+2^{2k-a}$ is nonincreasing at integer arguments $a\le2k$.

**If $\alpha=k$**, both color classes have size $k$. For $1\le j+1<k$, each gives at least two distinct $(j+1)$-sets. At size $k$, each class has a leaf, since the degrees in the class sum to $2k-1$. In the opposite class replace the leaf’s neighbor by the leaf. Doing this in both directions gives two more independent $k$-sets. The four sets meet one class in $0,1,k-1,k$ vertices, distinct since $k\ge3$. Thus $a_{j+1}\ge4$ and the ratio is at most $k+2^{k-2}$.

**If $\alpha=k+1$**, then $|O|=k-1$. When $a_{j+1}\ge2$, the general bound gives $m_j/a_{j+1}\le2^{k-2}$. When $a_{j+1}=1$, the subsets of $S$ force $j=k$. We must show $m_k\le2^{k-2}$.

Pair each subset of $O$ with its complement in $O$. If both arise from maximal independent $k$-sets $U,W$, then $U$ and $W$ are disjoint. A common vertex would lie in $S$ and have a neighbor in $O$, necessarily in $U$ or $W$, contradicting independence. Thus $U,W$ form a bipartition. Connectivity determines the bipartition up to exchange, so at most one complementary pair contributes twice. The pair $\lbrace\varnothing,O\rbrace$ contributes nothing. Its first member gives $S$, and any independent set containing $O$ misses all of $S$, hence has at most $k-1$ vertices. The $2^{k-2}$ pairs therefore give at most $2^{k-2}$ maximal $k$-sets.

## The root estimate

We have $a_j\le Ra_{j+1}$ throughout. The coefficients $b_j=a_jR^j$ of $I_T(Rx)$ are nondecreasing. In $(1-x)I_T(Rx)$ the terms below degree $\alpha+1$ have nonnegative coefficients summing to $b_\alpha$. For $|x|>1$ the leading term $-b_\alpha x^{\alpha+1}$ dominates their combined contribution in modulus. This proves the bound.

Lean checks the bipartition and counting arguments and the polynomial estimate. OpenAI Codex assisted with the proof and formalization.

## Reference

1. J. I. Brown and B. Cameron. [Maximum modulus of independence roots of graphs and trees](https://doi.org/10.1007/s00373-020-02160-1). *Graphs and Combinatorics* **36** (2020), 877–894. See [preprint, Corollary 3.4 and Conjecture 4.4](https://arxiv.org/pdf/1812.09775v1#page=21).
