# Formalization of Mantra Patel’s 13-gon counterexample to Lundström and Saud Maia Leite’s Question 6.4

**Abstract.** The linear coefficient of the Ehrhart polynomial of the order polytope of the full face lattice of a 13-gon is $-298495711/35302608$. We give a verified derivation of the counterexample recorded by the Open Problems Catalog [2] and Mantra Patel [3] to Lundström and Saud Maia Leite’s Question 6.4 [1].

## What changes when the extreme faces are included?

The order polytope consists of assignments of real numbers in $[0,1]$ to the faces that are weakly increasing under inclusion. For a nonnegative integer $t$, a lattice point in the dilate by $t$ assigns each face an integer from 0 to $t$, subject to the same inequalities. Question 6.4 asks whether every coefficient of this counting polynomial is nonnegative for every polygon. Lundström and Saud Maia Leite proved coefficient positivity for the crown poset of vertices and edges. Their question adds the empty face below and the polygon above. The known negative coefficient for the order polynomial of the 7-gon does not settle it, since the Ehrhart polynomial evaluates the order polynomial at $t+1$.

## Counting around the polygon

Fix the heights of the empty face and the polygon. If their difference is $s-1$, there are $t+2-s$ choices for the bottom height. Subtract it. All other heights now lie in $\lbrace0,\ldots,s-1\rbrace$.

For adjacent vertices of heights $i,j$ their common edge has $s-\max(i,j)$ possible heights. These choices are independent once all vertex heights are fixed. Define the matrix $K_s$ by $(K_s)_{ij}=s-\max(i,j)$. Matrix multiplication sums over the intermediate vertex heights and taking the trace identifies the last vertex with the first. Thus the number of assignments is

$$
L(t)=\sum_{s=1}^{t+1}(t+2-s)\operatorname{tr}(K_s^{13}).
$$

In particular $L(0)=1$, $L(1)=271445$ and $L(2)=1385949918$.

## Extracting the linear term

The count is a polynomial $P(t)$ of degree at most 28. Indeed, group assignments by the ordered partition of the 28 faces into equal-height classes. Each admissible partition with $j$ classes allows exactly $\binom{t+1}{j}$ choices of their distinct heights. This degree bound also follows from $1\le L(t)\le(t+1)^{28}$ once polynomiality is known.

Interpolate $P(t)-P(0)$ at $0,\ldots,28$. For $j>0$ the derivative at zero of the Lagrange basis polynomial is the product of $1/j$ and all $-i/(j-i)$ for $1\le i\le28$, $i\ne j$. Substituting the trace formula gives

$$
P'(0)=\sum_{j=1}^{28}\frac{(-1)^{j+1}}{j}\binom{28}{j}\bigl(L(j)-1\bigr)
=-\frac{298495711}{35302608}.
$$

This single coefficient rules out nonnegativity. The Open Problems Catalog [2] and Patel [3] recorded this coefficient in October 2026. The calculation here concerns the 13-gon alone. For a classification across polygon sizes and degrees, see Zuo [4].

**Formal verification.** Lean derives the counts from the face incidences, verifies the 29 samples, and proves the coefficient identity for every rational polynomial agreeing with the counts at all nonnegative integers. The Lean formalization used GPT-6.2 Astra.

## References

1. T. Lundström and L. Saud Maia Leite. [Order polytopes of crown posets](https://doi.org/10.1016/j.ejc.2025.104304). *European Journal of Combinatorics* **133** (2026), article 104304, Question 6.4. The [revised preprint](https://arxiv.org/abs/2504.05123) numbers it 6.5.
2. Open Problems Catalog. [Q3499: A 13-gon disproves polygon-face Ehrhart nonnegativity](https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/seven-more-2026-10-09/discrete/Q3499-proof.md), 9 October 2026.
3. M. Patel. [A negative Ehrhart coefficient for the order polytope of a polygon face lattice](https://github.com/mantrakp04/research-papers/blob/c0505c4261045f1ab5760a024f1dfc4fb8f725a8/polygon_ehrhart.md), 10 October 2026.
4. B. Zuo. [The signs of all Ehrhart coefficients for face lattices of polygons](https://doi.org/10.5281/zenodo.24554683). Zenodo (2026).
