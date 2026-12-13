# Proof of Edelsbrunner, Garber and Saghafian’s Conjecture C on maximal planar hypertriangulations

**Abstract.** A planar hypertriangulation has the maximum number of triangles if and only if no single triangle can be split into three by inserting an admissible interior label. This proves Conjecture C of Edelsbrunner, Garber and Saghafian at every level. The proof assigns each triangle a positive integer weight whose total depends only on the boundary.

## Maximality and maximum size

Let $A$ be a finite planar set with no three points collinear. For $1\le k<|A|$, place each $k$-subset of $A$ at the average of its elements. A hypertriangulation of level $k$ is an edge-to-edge triangulation of the convex hull of these averages, using some of the labels as vertices. Edge labels must differ by exchanging a single element. Coincident averages are permitted, but at most one label can be used at any location.

A refinement at the same level must have each new triangle contained in an old one. A hypertriangulation is *maximal* if no such refinement has more triangles. It is *maximum* if no hypertriangulation at this level has more triangles. Edelsbrunner, Garber and Saghafian [1, §6] proved the level-two case of their conjecture and discuss the convex-position case. They also assume no four input points are cocircular. The argument below uses only noncollinearity.

**Theorem.** A hypertriangulation is maximum exactly when no triangle contains in its strict interior the average of a label adjacent by one exchange to all three corners. In particular every maximal hypertriangulation is maximum.

## The weight of a triangle

Write $Ua=U\cup\lbrace a\rbrace$ and similarly for longer strings. Three pairwise adjacent labels either share $k-1$ elements or lie in a common set of size $k+1$. Indeed, given $Ua,Ub$, a third neighbor either contains $U$ or replaces one member of $U$ by both $a,b$.

Orient each triangle counterclockwise. In the two cases the labels and the points to count are as follows.

| Type | Labels | Points counted strictly inside $abc$ |
| --- | --- | --- |
| White | $Ua,Ub,Uc$ | $p\in A\setminus U$ |
| Black | $Xbc,Xca,Xab$ | $p\in X$ |

Give the triangle weight $1+2m$, where $m$ is the indicated count. The white triangle is a translated and scaled copy of $abc$. Each counted point gives the interior label $Up$. The black triangle is also centrally reflected, and the corresponding label is $(X\setminus\lbrace p\rbrace)abc$. Both labels are adjacent to all three corners. Thus a triangle of weight greater than one admits the required subdivision.

## Why the total weight is fixed

Lift a label to its incidence vector in the hypersimplex [2]

$$
\Delta(k,A)=\left\lbrace x\in[0,1]^A:\sum_{a\in A}x_a=k\right\rbrace.
$$

Projection by $x\mapsto\sum_a x_a a/k$ recovers the averages. The two triangle types are precisely its two-dimensional faces, obtained by varying three coordinates. Give each oriented face its weight with sign determined by the projected orientation.

We verify that the signed weights sum to zero on the boundary of every three-dimensional face. Four coordinates vary, and their sum is one, two or three. We use the following planar observation. For four points, the alternating sum of the four oriented triangle indicators vanishes away from their edges. For a convex quadrilateral it compares the two diagonal triangulations. If one point is inside the triangle of the other three it compares that triangle with its three pieces.

**Tetrahedra.** When the four coordinates sum to one or three, the projected vertices are respectively a translated scaling or a central reflection and scaling of the four inputs. Every input outside these four has the same eligibility on all four faces, so its signed contributions cancel by the observation. For the four inputs themselves, the omitted point is eligible on each face, both in the white case and in the black case. In convex position the constant terms cancel two against two. With an interior point the large triangle counts that point and has weight three before outside contributions, balancing three unit triangles.

**Octahedra.** When the sum is two, pair opposite faces. For the triple $a,b,c$ and fourth input $d$, one face is white with fixed set $Xd$ and the other black with fixed set $X$. Central reflection pairs the projections and reverses the induced boundary signs. The constants cancel, and $d$ is counted by neither face. For each outside point the difference of the two counts has coefficient $+1$ or $-1$ according as it lies outside or inside $X$. This coefficient is independent of the omitted input. The four white faces carry the alternating signs of the four triples, since each is obtained by fixing one coordinate to one in the oriented slice $\sum x_i=2$. The planar observation again gives cancellation.

## From faces to edges

We now assign numbers to directed edges of the hypersimplex. Reversing an edge must negate its number, and the sum around each triangular face must equal its signed weight. On any three-face, if these equations hold for all but one face of its boundary, they hold on the last as well. Indeed the weights sum to zero, and each edge occurs in opposite directions.

Introduce the inputs one at a time. Keep the weights defined with respect to the full set $A$ throughout. Suppose all edges between labels using only previously introduced inputs have been assigned, with every face equation satisfied. Initially there are no edges. Introduce $n$.

* For each old $(k-1)$-set $U$, the labels $Ua$ with $a$ old and $a\notin U$, together with $Un$, span a simplex. Choose one old label $Ub$ if available and assign zero to the edge from $Ub$ to $Un$. The triangles $Ub,Ua,Un$ now prescribe every other edge to $Un$ in this simplex. The remaining white triangles $Ua,Uc,Un$ satisfy their equations by the tetrahedron on these labels and $Ub$.
* Each unassigned edge has the form $Xna,Xnb$. Set its value by the black triangle with third label $Xab$. The other two edges were just assigned. Each such edge determines $X$ and the pair $a,b$ uniquely.
* The only unchecked triangles have $n$ in all three labels. For a white triangle $Xna,Xnb,Xnc$, vary two of $n,a,b,c$ with $X$ fixed. Of the eight faces of this octahedron only the given triangle has $n$ throughout. For a black triangle $Xnbc,Xnca,Xnab$, vary three of these four inputs instead. Again only the given face of this tetrahedron has $n$ throughout. The boundary cancellation proves both equations.

This completes the induction. The oriented boundary of a lifted triangulation is fixed. Indeed a supporting linear functional is maximized by choosing the $k$ largest input projections. At most two can tie at the cutoff, because three equal projections would be collinear. A supporting edge therefore has just two possible labels, forcing both its endpoints and excluding any additional vertex on it.

Summing the edge equations over the triangles cancels every interior edge. The remaining sum on the common boundary gives the same total weight for every hypertriangulation.

## The local test

Let $M$ be the common weight. Every triangulation has at most $M$ triangles. If no insertion is possible, each triangle has weight one and the count is $M$. Conversely, any admissible interior label splits its face into three by joining it to the corners, increasing the count by two. This proves both assertions. If all averages are collinear there are no triangles and the claims are immediate.

Lean proves the local equivalence and the maximality theorem using only the no-three-collinear condition. It realizes the weight as a sum of antisymmetric edge contributions, so the invariant follows directly by cancellation of interior edges. Discovered using GPT-6.2 Astra.

## References

1. H. Edelsbrunner, A. Garber and M. Saghafian. [Order-2 Delaunay triangulations optimize angles](https://doi.org/10.1016/j.aim.2024.110055). *Advances in Mathematics* **461** (2025), article 110055, §6, Conjecture C.
2. J. A. Olarte and F. Santos. [Hypersimplicial subdivisions](https://doi.org/10.1007/s00029-021-00722-6). *Selecta Mathematica* **28** (2022), article 4.
