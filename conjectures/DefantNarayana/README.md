# Disproof of real-rootedness for Narayana sums of generalized permutohedra in Defant’s Question 6.1

**Abstract.** A translate of the Fano matroid base polytope has 28 lattice points and a Narayana sum with a nonreal zero. This answers the generalized-permutohedron part of Defant’s Question 6.1 [1]. The construction uses only seven coordinates.

## Translating the Fano configuration

For a polytope $P$ with positive integral lattice points, its Narayana sum is

$$
\sum_{q\in P\cap\mathbb Z^n}\prod_{i=1}^n N_{q_i}(x),\qquad
N_m(x)=\sum_{j=1}^m\frac1m\binom mj\binom m{j-1}x^j.
$$

Defant asked whether this sum is real-rooted for every integral generalized permutohedron in the positive orthant. The example uses the intersection counts that Choe, Oxley, Sokal and Wagner [2, Example 11.1] used to disprove the half-plane property for the Fano basis polynomial. A translation makes these counts visible to the Narayana sum.

Index the coordinates by the seven nonzero vectors of $\mathbb F_2^3$. Fix a line $A$, the three nonzero vectors in a plane through the origin. For each independent triple $B$ set

$$
q_B=\mathbf1+\mathbf1_A+\mathbf1_B,\qquad P=\operatorname{conv}\lbrace q_B\rbrace_B.
$$

Here $\mathbf1_S$ denotes an indicator vector. Each coordinate ranges between two consecutive integers. A convex combination giving an integer vector must therefore use points identical in every coordinate. The displayed points are all the lattice points of $P$. They have positive coordinates with sum 13.

To check the exchange characterization of an integral generalized permutohedron [1], take bases $B,C$ and $i\in B\setminus C$. Expand $i$ in the basis $C$. Some vector $j$ with nonzero coefficient lies outside the span of $B\setminus\lbrace i\rbrace$, since $i$ itself does. Thus $j\in C\setminus B$. Replacing $i$ by $j$ in $B$ preserves independence, and the nonzero coefficient allows the reverse replacement in $C$. On the two lattice points these exchanges are opposite unit transfers.

## The obstruction

The possible values of $k=|A\cap B|$ are $0,1,2$. The four points outside $A$ lie in the other coset of its plane, so no three sum to zero. This gives four bases with $k=0$. Each outside pair sums to one point of $A$, leaving two choices on $A$ for an independent triple. This gives twelve bases with $k=1$. Any two points of $A$ and any outside point give the remaining twelve.

The polynomials $N_1,N_2,N_3$ are $x,x(1+x),x(1+3x+x^2)$. There are $k$ coordinates equal to three and $6-2k$ equal to two. Weighting $x^7(1+x)^{6-2k}(1+3x+x^2)^k$ by the three counts gives

$$
4x^7(1+x)^2 Q(x),\qquad Q(x)=7x^4+37x^3+63x^2+37x+7.
$$

The identity $28Q(x)=(14x^2+37x+14)^2+3x^2$ makes $Q$ strictly positive on the real line. Hence all four of its roots, counted with multiplicity, are nonreal.

Defant proved log-concavity for Narayana sums of translated matroid base polytopes [3, Proposition 8.1]. This example separates that property from real-rootedness. The Fano construction addresses the generalized-permutohedron question only. Defant’s revised preprint [3, §§9.1 and 9.3] credits Tuong Le, Shouda Wang and Krishna Menon with a different counterexample. Their integral binary nestohedron answers both parts of Question 6.1.

**Formal verification.** Lean checks positivity of coordinates, equal coordinate sums, distinctness and symmetric exchange for the 28 points. It verifies the polynomial identity and proves the existence of a nonreal zero. Discovered using GPT-6.2 Astra.

## References

1. C. Defant. [Fertilitopes](https://doi.org/10.1007/s00454-023-00488-y). *Discrete & Computational Geometry* **70** (2023), 713–752, Question 6.1.
2. Y.-B. Choe, J. G. Oxley, A. D. Sokal and D. G. Wagner. [Homogeneous multivariate polynomials with the half-plane property](https://arxiv.org/abs/math/0202034). *Advances in Applied Mathematics* **32** (2004), 88–187, Example 11.1.
3. C. Defant. [Log-concavity in Narayana transforms and stack-sorting fibers](https://arxiv.org/abs/2611.13479v2). arXiv:2611.13479v2 (2026).
