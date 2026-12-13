# Disproof of Olarte, Santos, Spreer and Stump’s Conjecture 3.5 on dual pairs in flag complexes

**Abstract.** In a two-dimensional flag complex without boundary, three rows and three columns of a grid form a dual pair with nine essential vertices. The boundary of the octahedron has only six vertices. This disproves Conjecture 3.5 of Olarte, Santos, Spreer and Stump [1].

## The obstruction

The intersecting dual of a family of faces consists of the faces meeting every member. Two families form a dual pair if each is the dual of the other. The essential vertices are those in inclusion-minimal members. They are the same on either side [1, Proposition 2.2]. An isomorphism identifies these vertices by a bijection carrying the two families of minimal members to their counterparts, possibly exchanging sides.

A complex is pure of dimension $d$ if every maximal face has $d+1$ vertices. It has no boundary in the sense of [1] if every $d$-element face belongs to at least two maximal faces. It is flag if every clique in its edge graph is a face.

The conjecture asks whether every dual pair in a pure $d$-dimensional flag complex without boundary occurs up to isomorphism on the boundary of the $(d+1)$-dimensional cross-polytope. This would give at most $2(d+1)$ essential vertices. To violate this bound in dimension two, it suffices to complete a three-by-three grid to a complex without boundary while preserving row-column duality.

## Completing the grid

Take nine vertices $(i,j)$ with indices modulo three. Join distinct cells in a common row or column. Add three pairwise nonadjacent vertices $h_0,h_1,h_2$, joining $h_k$ to exactly those cells with $j-i\ne k$. Take all cliques as faces, so the complex is flag.

Every clique of cells lies in one row or column. The six neighbors of $h_k$ form a cycle. Indeed, regard a cell as an edge between a row and a column in $K_{3,3}$. Removing the three cells with $j-i=k$ deletes a perfect matching, leaving a six-cycle. Two remaining cells are adjacent precisely when their edges are consecutive on this cycle.

Consequently the facets are the six grid lines and the eighteen triangles obtained by adjoining a center to an edge of its cycle. Each grid edge lies in its line and in exactly one such triangle, since its two endpoints have different differences $j-i$. Each edge at a center lies in the two triangles from consecutive cycle edges at its other endpoint. Thus the complex is pure of dimension two and every edge lies in two facets.

## Duality

A face meeting the three rows must contain one cell from each. Pairwise adjacency forces all three into one column. No larger face exists, and every column meets all rows. The converse follows by interchanging rows and columns. All nine cells are essential since the rows are minimal members. A bijection to essential vertices among the six vertices of the octahedron is impossible. This argument concerns dual pairs only and leaves the broader question on intersecting families of facets separate.

**Formal verification.** Lean checks purity, the existence of two distinct facets through each ridge, both dual equalities and the nine essential vertices. It rules out the required bijection even with an interchange of sides. Discovered using GPT-6.2 Astra.

## Reference

1. J. Olarte, F. Santos, J. Spreer and C. Stump. [The EKR property for flag pure simplicial complexes without boundary](https://doi.org/10.1016/j.jcta.2019.105205). *Journal of Combinatorial Theory, Series A* **172** (2020), article 105205, Conjecture 3.5. The [preprint](https://arxiv.org/abs/1710.02518) numbers it 3.8.
