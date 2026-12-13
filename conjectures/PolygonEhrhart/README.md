# Formalization of Mantra Patel’s 13-gon counterexample to Lundström and Saud Maia Leite’s Question 6.4

**Abstract.** The linear coefficient of the Ehrhart polynomial of the order polytope of the full face lattice of a 13-gon is $-298495711/35302608$. We give a verified derivation of the counterexample recorded by the Open Problems Catalog [2] and Mantra Patel [3] to Lundström and Saud Maia Leite’s Question 6.4 [1].

## What changes when the extreme faces are included?

A lattice point in the dilate by $t$ assigns each face an integer from 0 to $t$, weakly increasing under inclusion. Lundström and Saud Maia Leite proved coefficient positivity for the crown poset of vertices and edges. Their question adds the empty face below and the polygon above. The known negative coefficient for the order polynomial of the 7-gon does not settle it, since the Ehrhart polynomial evaluates the order polynomial at $t+1$.

## Counting around the polygon

Fix the heights of the empty face and the polygon. If their difference is $s-1$, there are $t+2-s$ choices for the bottom height. Subtract it. All other heights now lie in $\lbrace0,\ldots,s-1\rbrace$.

For adjacent vertices of heights $i,j$ their common edge has $s-\max(i,j)$ possible heights. These choices are independent once all vertex heights are fixed. Define the matrix $K_s$ by $(K_s)_{ij}=s-\max(i,j)$. Matrix multiplication sums over the intermediate vertex heights and taking the trace identifies the last vertex with the first. Thus the number of assignments is

$$
L(t)=\sum_{s=1}^{t+1}(t+2-s)\operatorname{tr}(K_s^{13}).
$$

In particular $L(0)=1$, $L(1)=271445$ and $L(2)=1385949918$.

## Extracting the linear term

Any polynomial $P$ giving these counts has degree at most 28. Indeed the all-zero assignment works and each of the 28 faces has at most $t+1$ choices, so $1\le P(t)\le(t+1)^{28}$ at all nonnegative integers.

Interpolate $P(t)-P(0)$ at $0,\ldots,28$. For $j>0$ the derivative at zero of the Lagrange basis polynomial is the product of $1/j$ and all $-i/(j-i)$ for $1\le i\le28$, $i\ne j$. Substituting the trace formula gives

$$
P'(0)=\sum_{j=1}^{28}\frac{(-1)^{j+1}}{j}\binom{28}{j}\bigl(L(j)-1\bigr)
=-\frac{298495711}{35302608}.
$$

This single coefficient rules out nonnegativity. It requires no assertion of minimality or classification of other polygons.

**Formal verification.** Lean derives the counts from the face incidences, verifies the 29 samples, and proves the coefficient identity for every rational polynomial agreeing with the counts at all nonnegative integers. The Lean formalization used GPT-6.2 Astra.

## References

1. T. Lundström and L. Saud Maia Leite. [Order polytopes of crown posets](https://www.sciencedirect.com/science/article/pii/S0195669825001969). *European Journal of Combinatorics*, Question 6.4. The [revised preprint](https://arxiv.org/abs/2504.05123) numbers it 6.5.
2. Open Problems Catalog. [Solution of Q3499](https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/seven-more-2026-10-09/discrete/Q3499-proof.md), 9 October 2026.
3. M. Patel. [The polygon Ehrhart counterexample](https://github.com/mantrakp04/research-papers/blob/c0505c4261045f1ab5760a024f1dfc4fb8f725a8/polygon_ehrhart.md), 10 October 2026.
4. B. Zuo. [Classification for polygons, with code and certificates](https://doi.org/10.5281/zenodo.24554683). Zenodo (2026).
