# Solution to Ferroni and Schröter’s Problem 3.5 on the initial entries of matroid base polytope f-vectors

**Abstract.** For every nonnegative integer $c$ there are two connected rank-two matroids on equally many elements whose base polytopes agree in the first $c$ face counts and differ by one facet. The construction hides a parity distinction from all faces with small support.

Ferroni and Schröter [1, Problem 3.5] asked whether a universal number of initial entries determines the entire face vector. Write $f_k$ for the number of $k$-dimensional faces, starting with the vertices at $k=0$.

## Two parity classes

Fix $m\ge4$ with $m>c+1$. For each nonempty subset $S$ of $[m]$ make a class of $2|S|$ elements

$$
(S,j,b),\qquad j\in S,\qquad b\in\lbrace0,1\rbrace.
$$

One matroid uses the classes with $|S|$ even, the other those with $|S|$ odd. A basis is any pair from distinct classes. For basis exchange, remove an element of one basis absent from a second. At least one element of the second lies outside the class of the remaining element, so it supplies a valid replacement. There are at least three classes of each parity. Any two elements therefore have a common partner forming a basis with either. Equivalently, each pair belongs to a circuit, either the pair itself in one class or a triple from three different classes. Thus the matroids are connected. For each fixed $j$, toggling any other label pairs up the two parities. The ground sets therefore have the same size $n$.

## The support of a face

The base polytope is the convex hull of the basis indicators. A nonempty face is determined by the maximizing bases for some real element weights, with each basis weighted by the sum of its two entries. Call the union of those bases its support. On a support of size $s$ there are just two possibilities.

* If the largest weight occurs in at least three classes, the maximizing bases are all pairs on the support from distinct classes. The dimension is $s-1$. Indeed any two elements have a common partner in a third class, so the differences of basis indicators span the entire coordinate-sum-zero space on the support.
* Otherwise the maximizing pairs form a complete bipartite graph. With two highest classes take the top elements of each. With a single highest class take its top elements against all highest elements outside it. The dimension is $s-2$. The coordinate sums on the two sides are separately fixed, and differences within each side are realized using a common partner.

Conversely the first shape is exposed by weight one on the support and zero elsewhere. For the second, give weight two to the side in one class, one to the opposite side outside that class and zero elsewhere.

## A bijection and its limit

A $k$-face with $k<c$ uses at most $k+2\le c+1<m$ elements. Choose the least label $r$ absent from the marked positions $j$ of its support. In each element toggle membership of $r$ in $S$. This preserves the mark, reverses the parity and preserves exactly which elements share a class. Hence the new family has the same shape and dimension. The missing marks have not changed, so the rule is its own inverse. This proves equality of $f_k$ for every $k<c$.

The full polytope has dimension $n-1$. A facet of the first shape omits exactly one element. All classes have at least two elements, so all $n$ omissions work. A facet of the second shape uses the whole ground set and separates one entire class from its complement. Different classes give distinct facets since there are at least three classes. Thus $f_{n-2}$ equals $n$ plus the number of classes. Exactly one even subset, the empty set, was omitted. The odd matroid therefore has one more facet.

For $m=4$ the even class sizes are six fours and one eight, and the odd sizes are four twos and four sixes. Both matroids have 32 elements and 432 bases, but the facet counts are 39 and 40.

**Formal verification.** Lean proves basis exchange, the common-partner property, the face descriptions and their real affine dimensions. It verifies the parity bijection and the exact facet difference. Discovered using GPT-6.2 Astra.

## Reference

1. L. Ferroni and B. Schröter. [Face enumeration for split matroid polytopes](https://doi.org/10.1017/S0963548325000021). *Combinatorics, Probability and Computing* **34** (2025), 528–544, Corollary 2.12 and Problem 3.5. [Preprint](https://arxiv.org/abs/2310.05487).
