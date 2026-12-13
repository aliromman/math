# Disproof of the Brosch–Puges double-caterpillar conjecture on tree profiles (Conjecture 1)

For each $k\ge7$, three caterpillars joined at two forks outperform a double caterpillar at the same limiting density of the $k$-leaf caterpillar. The improvement is in the density of the even tree on six leaves. Two choices of branch proportions cover the entire range of $k$.

## The proposed boundary

In an unordered rooted binary tree, a set of leaves induces a pattern by retaining the branches leading to the selected leaves and suppressing vertices with just one surviving child. The density of a pattern with $j$ leaves is the proportion of $j$-subsets inducing it. A point of the joint profile is a pair of limiting densities on the same sequence of trees, with strictly increasing leaf counts and convergent densities of all finite patterns.

Write $C_k$ for the caterpillar, which has a leaf at each fork, and $E_6=C_3\star C_3$, where $\star$ joins two trees below a new root. A double caterpillar with limiting branch proportions $p,1-p$ gives the point $(g_k(p),h(p))$ for the patterns $C_k,E_6$, where

$$
g_k(p)=p^k+(1-p)^k+k\big[p(1-p)^{k-1}+(1-p)p^{k-1}\big],
$$

$$
h(p)=20[p(1-p)]^3.
$$

Indeed, a caterpillar lies in one branch or has just one selected leaf on one side. The even tree requires three leaves on each side. Brosch and Puges [1] conjectured that $h(p)$ is greatest among all attainable second coordinates at $g_k(p)$ for every $k\ge4$ and $p\in[0,1]$.

## Adding one fork

Use three caterpillars $A,B,C$ in the tree $A\star(B\star C)$, with limiting proportions $u,v,v$, where $q=1-u=2v$. For fixed sample size the branch counts converge to the multinomial law with these probabilities. Indeed, the number with counts $a,b,c$ is the product of the three corresponding binomial coefficients. Divide by the binomial coefficient for $a+b+c$ leaves in the whole tree and take leading terms. Every nonempty selection in a single branch gives a caterpillar, so these counts determine the pattern. This proves convergence for all finite patterns.

The even tree can split three and three at either fork, giving $Y=20(uq)^3+20v^6$. The contribution from $j\ge3$ leaves all in $B\star C$ inducing a caterpillar is $2(j+1)v^j$. Splitting the sample at the outer fork therefore gives

$$
X_k=u^k+2(k+1)v^k+k\big(qu^{k-1}+2kuv^{k-1}\big).
$$

**For $k\ge14$**, use $106n+1,47n+1,47n+1$ leaves. Then $u=53/100$, $q=47/100$ and

$$
Y=\frac5{16}+\frac{18048673}{3200000000000}>\frac5{16}\ge h(p)
$$

for every $p$. To match the first coordinate, note that $q(2u)^{13}>1$ and $u\ge q$, so

$$
X_k\ge u^k+kqu^{k-1}\ge(k+1)qu^{k-1}
\ge\frac{k+1}{2^{k-1}}=g_k(1/2).
$$

Since $X_k\le1=g_k(1)$, continuity gives $g_k(p)=X_k$ for some $p\in[1/2,1]$.

**For $7\le k\le13$**, use $196n+1,2n+1,2n+1$ leaves. Thus $u=49/50$, $q=1/50$. Put $t=q+q^5/4$. Substitution of these rationals into the displayed formulas gives, for each of the seven integers,

$$
g_k(t)\le X_k\le g_k(q),\qquad h(t)<Y.
$$

Continuity gives $p\in[q,t]$ with $g_k(p)=X_k$. Since $t<1/2$, we have $h(p)\le h(t)<Y$.

Both sequences have $200n+3$ leaves. Lean verifies the profile limits, the seven rational comparisons and the uniform argument for $k\ge14$. The proof leaves $k=4,5,6$ untouched. AI assistance contributed to the construction and proofs.

## Reference

1. D. Brosch and D. Puges. [Getting to the root of the problem: sums of squares for limits of trees](https://doi.org/10.1007/s10107-025-02305-1). *Mathematical Programming* **218** (2026), 505–561, equations (12)–(13) and §5.2, Conjecture 1.
