# Disproof of Berend, Ernst, Kontorovich and Kumar’s Conjecture 5.2 on optimal bases for k-wise independent bits

**Abstract.** For even $2\le k<n$, the nondegenerate interior feasibility intervals of the optimal bases for the all-ones problem occur in lexicographic order. Their closures tile $[0,1]$. Conjecture 5.2 of Berend, Ernst, Kontorovich and Kumar [1] fails with the literal endpoint convention. A basis can regain feasibility at the deterministic bias $p=1$.

## The moment problem

Among $n$ Bernoulli variables of common mean $p$, independent in every group of $k$, maximize the probability that all are one. Symmetrizing preserves that probability. The count $X$ of ones has the same factorial moments through order $k$ as $Y\sim\operatorname{Bin}(n,p)$. Conversely, given such a count, choose a uniform word of weight $X$. The factorial moments give the required probabilities of simultaneous ones, and inclusion–exclusion gives independence.

Write $k=2m$. The dual-feasible bases of [1, §5] consist of $n$ and $m$ disjoint adjacent pairs $a_i,a_i+1$ in increasing order below $n$. For a basis $A$ the weights $w_u$ are determined by

$$
\sum_{u\in A}w_u f(u)=\mathbb E_p f(Y)\qquad(\deg f\le k).
$$

In fact $w_u$ is the expectation of the cardinal interpolation polynomial at $u$. Feasibility means all weights are nonnegative. The cardinal polynomial $Q_A$ at $n$ is a product of the paired linear factors normalized at $n$. Thus it majorizes the indicator of $n$ on the integer grid. A feasible basis attains the resulting upper bound $\mathbb E_p Q_A(Y)$.

Write $L(A)$ for the biases $p\in[0,1]$ at which $A$ is feasible. The conjecture treats every $L(A)$ of positive length as a closed interval and asserts that the map to those intervals preserves lexicographic order. Its first requirement already fails.

For $n=3$, $k=2$ the basis $\lbrace0,1,3\rbrace$ has weights $(1-p)(1-2p),3p(1-p),p^2$. Its feasibility set is $[0,1/2]\cup\lbrace1\rbrace$, disproving the proposed closed-interval property.

**Corrected theorem.** Retain the bases feasible on an interval of positive length. For each take the closure in $\mathbb R$ of its feasibility set restricted to $0<p<1$. The resulting nondegenerate closed intervals cover $[0,1]$. Every point in an earlier interval is at most every point in a later one, in lexicographic order of the starts $a_i$.

## A sign test

For a fixed pair put

$$
h(x)=(n-x)\prod_{j\ne i}(x-a_j)(x-a_j-1).
$$

On the grid $h\ge0$. For either $c=a_i$ or $c=a_i+1$, the expectation of $(Y-c)h(Y)$, once nonnegative at $0<p<1$, is strictly positive at every $p<q<1$. Indeed the ratio of the binomial probabilities at $q$ and $p$ is $Cr^x$ with $C>0$ and $r>1$. Subtract $Cr^c$ times the first expectation from the second. The summands have the sign of

$$
(r^x-r^c)(x-c)h(x).
$$

They are nonnegative, with strict inequality at the other endpoint of the pair.

On the basis, the test with $c=a_i$ measures a positive multiple of $w_{a_i+1}$. The test with $c=a_i+1$ measures a negative multiple of $w_{a_i}$. Hence the former weight stays nonnegative to the right of a feasible bias and the latter to its left. Since $w_n$ is always nonnegative, feasibility persists between any two interior feasible biases.

Now let $A$ precede $B$ and choose their first differing pair. With $c=a_i+1$ the test polynomial vanishes on the common earlier pairs and is nonnegative at every node of $B$. Its expectation is nonpositive whenever $A$ is feasible. The sign test precludes feasibility of $B$ strictly before $A$ in the interior. The weak ordering passes to closures.

## Why the intervals cover

At an interior bias choose $A$ minimizing $\mathbb E_p Q_A(Y)$ over the finitely many bases. If some $w_u<0$, let $L_u$ be its cardinal polynomial. It must be negative somewhere on the grid. Increase $\lambda$ from zero in $Q_A+\lambda L_u$ until the first new grid zero appears. All old zeros except $u$ remain, the value at $u$ becomes positive, and the value at $n$ stays one.

This polynomial has degree at most $k$ and now has $k$ distinct grid zeros. Its roots are simple. Starting at the right, every other gap between successive roots has negative sign, so each such gap contains no grid point. The roots therefore occur in adjacent pairs. We have another basis polynomial with strictly smaller expectation, a contradiction.

Thus every interior bias is covered. Bases without an interval of positive length contribute at most finitely many interior points in total. The remaining finite union of closed intervals contains a dense subset of $[0,1]$, hence the whole interval. Consecutive intervals meet at a single point. Hermann [2] proved a complementary reflection law for the interior supports and exceptional biases.

**Formal verification.** Lean works with the count moments and proves the endpoint counterexample, the interval order and coverage. The interpretation as an optimization problem uses the symmetrization and polynomial majorant above. Discovered using GPT-6.2 Astra.

## References

1. D. Berend, P. A. Ernst, A. Kontorovich and R. Kumar. [Exact expressions for the maximal probability that all k-wise independent bits are 1](https://doi.org/10.1007/s10959-026-01487-4). *Journal of Theoretical Probability* **39** (2026), article 58, §5, Conjecture 5.2.
2. R. Hermann. [Reflection of optimal supports for k-wise independent bits](https://arxiv.org/abs/2609.25595v1). arXiv:2609.25595v1 (2026).
