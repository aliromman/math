# Disproof of Dossou-Olory and Wagner’s conjecture on four-branch extremizers for the inducibility of the five-leaf tree A₅

A single rotation at the root increases the limiting proportion of the five-leaf tree $A_5$ in every member of the four-branch family proposed by Dossou-Olory and Wagner [1]. The gain depends only on the leaf counts of the three subtrees involved in the rotation.

## The candidate extremizers

Write $(A,B)$ for the rooted binary tree obtained by joining $A,B$ under a new root. The children are unordered. A balanced quartet consists of two sibling pairs under a common root. The tree $A_5$ joins a leaf and a balanced quartet. A set of leaves induces a pattern by taking its minimal connecting subtree, rooted at the common ancestor nearest the selected leaves, and suppressing vertices with just one child.

For a tree $T$ with $N\ge5$ leaves, let $d(T)$ be the number of five-leaf subsets inducing $A_5$ divided by $\binom N5$. Its inducibility $I_2(A_5)$ is the limit of the maximum of $d(T)$ over trees with $N$ leaves as $N\to\infty$ [2].

An even tree splits at each fork into subtrees whose leaf counts differ by at most one. Dossou-Olory and Wagner proposed trees of the form

$$
(T_1,(T_2,(T_3,T_4))),
$$

where $T_i$ is even with $\lfloor x_i n\rfloor$ leaves for positive constants $x_i$ summing to one and sufficiently large $n$. Their conjecture asks whether some such choice of proportions gives densities tending to $I_2(A_5)$.

## The gain under rotation

Suppose $A,B,C$ have $a,b,c$ leaves. Compare $((A,B),C)$ to $(A,(B,C))$. A selection missing one of the three branches induces the same pattern before and after rotation. If all three are used, a new copy of $A_5$ must have one leaf in $A$ and two each in $B,C$. Every such selection works, since any pair of leaves induces the same two-leaf tree. An old copy using all three branches instead has two leaves each in $A,B$ and one in $C$. Thus the net gain in copies is

$$
a\binom b2\binom c2-c\binom a2\binom b2
=\frac{abc(b-1)(c-a)}4.
$$

If the three fractions of the total leaf count converge to $\alpha,\beta,\gamma>0$, division by $\binom{a+b+c}5$ gives a limiting gain of $30\alpha\beta^2\gamma(\gamma-\alpha)$.

In a proposed sequence choose the root branch with smaller limiting share, breaking ties arbitrarily. Call its two children $A,B$ and the opposite branch $C$. Both child shares are positive. If the chosen branch is $T_1$, each tends to $x_1/2$. Otherwise the shares tend to $x_2$ and $x_3+x_4$. In either case $\alpha<\alpha+\beta\le\gamma$. The limiting gain is therefore strictly positive.

The rotation preserves the actual number of leaves, which tends to infinity even with the floors. If the original densities tended to the inducibility, the rotated densities would tend to a strictly larger number than the limit of the maxima at those same sizes. This contradiction excludes every proposed choice of proportions.

Lean verifies the finite rotation identity and the contradiction for all four positive proportions. The argument does not determine $I_2(A_5)$. OpenAI Codex assisted with the proof and formalization.

## References

1. A. A. V. Dossou-Olory and S. Wagner. [On the inducibility of small trees](https://doi.org/10.23638/DMTCS-21-4-13). *Discrete Mathematics & Theoretical Computer Science* **21** (4) (2019), article 13, [conjecture on p. 5 and Figure 6](https://arxiv.org/pdf/1811.12010v3#page=5).
2. É. Czabarka, L. A. Székely and S. Wagner. [Inducibility in binary trees and crossings in random tanglegrams](https://doi.org/10.1137/16M1060741). *SIAM Journal on Discrete Mathematics* **31** (2017), 1732–1750.
