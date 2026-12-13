# Solution to George’s problem on the rational degree roots of graphs of a given order

For a finite simple graph $G$ of order $n$, write

$$
D_G(x)=\sum_{v\in V(G)}x^{\deg(v)}.
$$

George [1, §4.1] asked which negative rational numbers can be roots of $D_G$ at a prescribed order. The sum of the coefficients gives one divisibility condition. The parity of the degree sum supplies the other.

**Theorem.** Let $p,q$ be coprime positive integers. For an integer $n\ge0$, there exists a simple graph of order $n$ with degree root $-p/q$ if and only if $n=(p+q)k$ for a nonnegative integer $k$ which must be even when $n$ is even.

Equivalently, $p+q$ must divide $n$ at odd orders, and $2(p+q)$ must divide $n$ at even orders. In particular $-1$ occurs precisely at multiples of four. George’s Table 4.1 already gives the case $n=8$, where two disjoint edges and four isolated vertices have polynomial $4+4x$. Thus the suggested equality $p+q=n/2$ for even orders is too restrictive.

## Two evaluations at one

Suppose $D_G(-p/q)=0$. The primitive polynomial $qx+p$ divides $D_G$ over $\mathbb Z$ by Gauss’s lemma. Write $D_G=(qx+p)H$. Evaluation and differentiation at one give

$$
n=(p+q)H(1),\qquad 2|E(G)|=qH(1)+(p+q)H'(1).
$$

Set $k=H(1)$. If $n$ is even and $p+q$ is odd, the first identity forces $k$ to be even. If $p+q$ is even, coprimality makes $q$ odd, so the second identity forces $k$ to be even.

## Realization by matchings

Conversely, suppose $n=(p+q)k$ with the stated parity. At least one of $qk$ and $pk$ is even. Otherwise $n$ would be even and $k$ odd.

If $qk$ is even, pair $qk$ vertices into disjoint edges and leave $pk$ isolated. The polynomial is $pk+qkx$, as desired. This covers $n=0$ as well, with the zero polynomial.

If $qk$ is odd, pair $pk$ vertices and leave $qk$ isolated. This time the root is $-q/p$. Taking the complement inverts every nonzero root, since each degree $d$ becomes $n-1-d$ and

$$
D_{\overline G}(x)=x^{n-1}D_G(1/x)\qquad(x\ne0).
$$

The complement therefore realizes $-p/q$.

George gave the complement identity and the odd-order constructions. Brown and George [2] subsequently listed the general classification among their questions. Lean verifies both directions for $p,q>0$. It also verifies George’s divisibility prediction $p+q\mid n$ for the reduced fraction $0/1$, where it is immediate. Discovered using GPT-6.2 Astra.

## References

1. I. C. George. [On the degree polynomial of graphs](https://dalspaceb.library.dal.ca/server/api/core/bitstreams/b38bd694-b1b7-4993-a49f-b0d2dc04cc0b/content). Thesis, Dalhousie University (2023), §4.1, pp. 96–97.
2. J. I. Brown and I. C. George. [On the roots of degree polynomials](https://ajc.maths.uq.edu.au/pdf/92/ajc_v92_p164.pdf). *Australasian Journal of Combinatorics* **92** (2025), 164–183, esp. p. 181.
