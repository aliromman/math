# Disproof of the quadrilateral case of Straus’s Conjecture 1

**Abstract.** We construct a convex nonagon with a largest inscribed quadrilateral sharing exactly one boundary side and occupying two thirds of the area. A regular heptagon admits a quadrilateral occupying a strictly larger fraction. This refutes the quadrilateral case of Straus's conjecture.

## The proposed extremizer

Fix an integer $n\ge3$ and a compact planar convex body $K$ with interior. Consider positive-area $n$-gons whose distinct vertices lie on $\partial K$ in counterclockwise boundary order, allowing collinear boundary points. Suppose some largest such polygon has an entire side on $\partial K$. Straus [1, Conjecture 1] proposed that the fraction of the area of $K$ occupied by this polygon is smallest when $K$ is a regular $(2n-1)$-gon.

For $n=3$ the hexagon of Fleischer et al. [2, Lemma A.4 and Figure 13] already gives a body-to-triangle ratio of $9/4$, exceeding the regular pentagon's $\sqrt5$. We give a separate obstruction at $n=4$.

![The maximizing trapezoid in the nonagon and a comparison quadrilateral in the regular heptagon.](diagram.svg)

## A nonagon with ratio two thirds

Take the convex hull $K$ of the following nine points.

| $x$ | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| $y$ | $\pm4$ | $\pm8$ | $\pm9$ | $\pm8$ | $0$ |

The successive slopes $4,1,-1,-8$ of the upper boundary decrease, and the lower boundary is its reflection. The four vertical strips have areas $12,17,17,8$, so $|K|=54$. The trapezoid on $(0,\pm4)$ and $(3,\pm8)$ has area $3(8+16)/2=36$. Its side at $x=0$ is on the boundary. The other three sides have midpoints $(3,0)$ and $(3/2,\pm6)$, all strictly interior.

To prove maximality, use the diagonal formula for a quadrilateral $ABCD$ in boundary order,

$$
2|ABCD|=|\det(C-A,D-B)|.
$$

The determinant is affine in each point separately. Therefore its absolute value anywhere on $K^4$ is bounded by the largest absolute value on four vertices of $K$, with no ordering restriction needed for this bound.

For a chord between vertices with absolute horizontal displacement $j$, the largest possible absolute vertical displacement is $D_j$, where the coordinate table gives

$$
(D_0,D_1,D_2,D_3,D_4)=(18,17,16,12,4).
$$

The determinant for two such chords is at most $iD_j+jD_i$ in absolute value. For $i=0,1,2,3,4$ the respective maxima over $j$ are $72,72,72,72,72$. Thus every quadrilateral has area at most $36$, and the trapezoid attains the fraction $36/54=2/3$.

## Comparison with the heptagon

It suffices to exhibit one quadrilateral in the regular heptagon. Put $\theta=2\pi/7$ and use vertices $0,2,4,6$ counterclockwise on the unit circle. The angular gaps are $2\theta,2\theta,2\theta,\theta$. Summing the oriented determinants of consecutive radii gives the fraction

$$
\frac{3\sin(2\theta)+\sin\theta}{7\sin\theta}
=\frac{1+6\cos\theta}{7}.
$$

To compare exactly, set $c=\cos\theta>1/2$. The sum of the seventh roots of unity gives $1+2\cos\theta+2\cos(2\theta)+2\cos(3\theta)=0$, hence $8c^3+4c^2-4c-1=0$. The polynomial is increasing above $1/2$ and negative at $11/18$, so $c>11/18$. The displayed fraction is therefore greater than $2/3$.

This disproves the prediction at $n=4$. The single shared side also places the example in the corresponding case of Straus's Conjecture 2. Related sharp-ratio questions appear in Erdős, Purdy and Straus [3, Problem 3.5].

Lean verifies the exact nonagon ratio, maximality and the unique shared edge. For the heptagon it certifies the strict comparison by showing that the quadrilateral area exceeds $185/100$ while the body area is at most $2753/1000$. The formal conclusion negates the $n=4$ case and hence Conjecture 1. Discovered using GPT-6.2 Astra.

## References

1. E. G. Straus. [Some extremal problems in combinatorial geometry](https://doi.org/10.1007/BFb0062546). *Combinatorial Mathematics*, Lecture Notes in Mathematics **686** (1978), 308–312, p. 309.
2. R. Fleischer, K. Mehlhorn, G. Rote, E. Welzl and C. Yap. [Simultaneous inner and outer approximation of shapes](https://doi.org/10.1007/BF01758852). *Algorithmica* **8** (1992), 365–389.
3. P. Erdős, G. Purdy and E. G. Straus. [On a problem in combinatorial geometry](https://users.renyi.hu/~p_erdos/1982-09.pdf). *Discrete Mathematics* **40** (1982), 45–52.
