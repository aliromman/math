# Proof of Palsson and Yu’s Conjecture 10 on planar point sets with four triangle congruence classes

**Abstract.** Seven is the largest size of a planar set determining exactly four congruence classes of triangles, and equality characterizes the regular heptagon. We reduce the question to six abstract edge colorings. Five force incompatible midpoints on perpendicular bisectors. The sixth has a cyclic symmetry of order seven.

## The four classes

Palsson and Yu [1] proved the corresponding result for three classes and the regular hexagon. Their Conjecture 10, numbered 4.1 in the preprint, asks for the next case. Congruence allows reflection and keeps scale fixed. Triples of distinct collinear points also count.

Color each edge by its squared length. The multiset of three colors records exactly the congruence class of a triple. In a regular heptagon, number the chord lengths by cyclic distance $1,2,3$. The positive gaps between three successive vertices sum to seven. Their unordered partitions are $1+1+5$, $1+2+4$, $1+3+3$ and $2+2+3$, giving the four types

$$
(1,1,2),\quad(1,2,3),\quad(1,3,3),\quad(2,2,3).
$$

## Classifying seven vertices

Suppose seven points give at most four classes. No four vertices have all six edges of one color, since there is no planar equilateral tetrahedron. For fixed vertices $a,b$, at most two other vertices have the same ordered pair of colors to $a,b$, since two circles with distinct centers intersect in at most two points.

The following enumeration imposes just these restrictions and the bound of four types. Number vertices from zero. On adding vertex $j$, append colors of edges $0j,1j,\ldots,(j-1)j$ successively. At each step try each existing color and one fresh color. Discard a row as soon as any completed edges violate a restriction. At the end of each vertex, identify rows up to vertex permutation and color renaming. This can be done by trying all vertex orders, renaming colors $0,1,\ldots$ by first occurrence and keeping the lexicographically least string. Every restriction is inherited by subsets, so this procedure loses no realizable pattern.

For two through seven vertices the numbers of rows are $1,3,24,32,31,6$. Representatives of the final six are shown with one block per added vertex.

| Row | Edge colors |
| --- | --- |
| I | 0 00 001 0101 10011 111000 |
| II | 0 00 001 0101 10101 110100 |
| III | 0 00 011 0110 10101 101100 |
| IV | 0 00 011 0110 10101 110100 |
| V | 0 01 100 2332 23321 322300 |
| VI | 0 01 102 1202 21201 221100 |

## The midpoint test

Write $d_{ij}$ for the distance from vertex $i$ to vertex $j$. Use $M(ab,uxv)$ when $u,x,v$ each have equal distances to $a$ and $b$, and $d_{xu}=d_{xv}$. The three points lie on the perpendicular bisector of $ab$, so $x$ is the midpoint of $uv$. Reading the color equalities gives the following contradictions.

* In I, $M(35,416)$ and $M(34,506)$ make vertices $1,0$ the midpoints of the segments from $4,5$ to $6$. Thus $d_{45}=2d_{10}$ and $d_{56}=2d_{50}$. But $d_{45}=d_{50}$ and $d_{56}=d_{10}$.
* In II, $M(24,063)$ and $M(46,213)$ give $d_{03}=2d_{06}$ and $d_{23}=2d_{21}$. Yet $d_{03}=d_{21}$ and $d_{23}=d_{06}$.
* In III and IV, respectively $M(56,102)$ and $M(34,102)$ imply $d_{12}=2d_{10}$, while $d_{12}=d_{10}$.
* In V, $M(03,142)$ and $M(03,152)$ give two different midpoints of the same segment.

In VI the shift along the cycle $(0,1,3,5,6,4,2)$ preserves all edge lengths. The points span the plane. A finite collinear set has only its two extreme points at maximum distance, and a seven-cycle cannot preserve this pair. An isometry matching three noncollinear vertices then matches the rest by their distances to these three.

The shift fixes the centroid. Its seventh power fixes every vertex and hence is the identity on the plane. The isometry is therefore a nonidentity rotation of order seven, and its orbit is a regular heptagon.

## Excluding larger sets

If eight points gave at most four classes, deleting any one would leave a regular heptagon. Fix two points $A,B$. Deleting any of the six others must leave exactly two points at distance $AB$ from $A$. The deleted point's membership in this distance class must therefore be constant over all six choices. If all belong, the remaining count is six. If none belong, it is one. Both are impossible.

Any larger set, finite or infinite, contains eight points. Lean verifies the enumeration including relabelings, the geometric exclusions, the rotation argument and the extremal statement for arbitrary planar sets. Discovered using GPT-6.2 Astra.

## Reference

1. E. A. Palsson and E. Yu. [On optimal point sets determining distinct triangles](https://doi.org/10.37236/12360). *Electronic Journal of Combinatorics* **31** (2024), no. 2, P2.24, Conjecture 10. [Preprint](https://arxiv.org/abs/2308.13107), Conjecture 4.1.
