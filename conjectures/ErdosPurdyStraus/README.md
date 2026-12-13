# Solution to Erdős–Purdy–Straus Problem 3.4 on the sharp area ratio for a largest inscribed triangle with a boundary side

**Abstract.** Among planar convex bodies with a largest inscribed triangle having a whole side on the boundary, the maximum ratio of body area to triangle area is $\pi-4\arctan t-t^2$, where $(1+t)^4=2(1+t^2)$ and $0<t<1/4$. We construct a body attaining the bound. An involution pairing its horizontal sections also gives the upper bound for bodies without symmetry.

## Problem 3.4

Write $M(K)$ for the largest area of a triangle in a compact convex set $K\subset\mathbb R^2$ with nonempty interior. The same maximum results if all vertices must lie on the boundary. With two vertices fixed, the absolute area is convex along a line through the third, so moving it to one endpoint of the section cannot decrease the area. Repeat for each vertex.

Erdős, Purdy and Straus [1, p. 52] ask for the maximum of $|K|/M(K)$ when some largest triangle has a side on $\partial K$. Straus [2, Lemma 2] had asserted the bound $\sqrt5$. This is sharp for pentagons, but Fleischer et al. [3, Appendix] gave a hexagon with a largest triangle having precisely one boundary side and ratio $9/4>\sqrt5$.

**Theorem.** The sharp maximum is

$$
\pi-4\arctan t-t^2=2.3075689464\ldots,
\qquad (1+t)^4=2(1+t^2),\qquad 0<t<1/4.
$$

The expanded polynomial $t^4+4t^3+4t^2+4t-1$ increases strictly on the positive axis and changes sign on the stated interval. The parameter is therefore unique.

![Two maximizing triangles in the same body. The first has its base on the boundary. The second uses paired heights.](diagram.svg)

## Eliminating the section centers

Normalize a largest triangle by an affine map to $A=(-1/2,0)$, $B=(1/2,0)$, $C=(0,1)$ with $AB$ the boundary side. Ratios are unchanged. A supporting line at the midpoint of $AB$ contains both endpoints, so $K$ lies above the base. A point above height one or an extension of the base would enlarge the triangle. Thus the heights are $[0,1]$ and the base section is $AB$.

Write the section at height $y$ as $[l(y),r(y)]$ and its width as $f(y)$. The oriented double area at $(b,0),(u,y),(v,z)$ is $zu-yv-(z-y)b$. For $0\le y\le z\le1$ take $(b,u,v)=(-1/2,r(y),l(z))$ and $(1/2,l(y),r(z))$. Both values lie in $[-1,1]$. Their difference gives

$$
z-y+zf(y)+yf(z)\le2. \tag{1}
$$

Taking $z=1$ yields $f(y)\le1+y$. The area is $\int_0^1 f(y)\thinspace dy$, so only widths remain to be optimized.

## An extremal width

For the integral, a useful pairing $z=s(y)$ should reverse the interval and have derivative $-y/z$, the negative ratio of the two width coefficients in (1). This suggests $y^2+z^2$ constant. Set

$$
R=1+t^2,\qquad m=\sqrt{R/2}=(1+t)^2/2,\qquad s(y)=\sqrt{R-y^2}.
$$

Then $s$ interchanges $t$ and one, is its own inverse on $[t,1]$ and fixes $m$. Use centered sections of width $w(y)=1+y$ up to height $t$. Above $t$ take

$$
w(y)=2s(y)/R-|1-y/m|.
$$

The identities $2m-2t=R=2m^2$ give matching value $1+t$ and derivative one at the join, and $w(1)=0$. The upper piece is concave as the sum of a concave circular arc and a negative absolute value. Thus $w$ is concave throughout and $1-y\le w(y)\le1+y$. The centered sections define a compact convex body.

For $t\le y\le z$, Cauchy–Schwarz and the triangle inequality give

$$
zs(y)+ys(z)\le R,\qquad
z|1-y/m|+y|1-z/m|\ge z-y.
$$

These prove (1) for $w$, with equality at $z=s(y)$ when $y\le m\le z$. For $y<t\le z$, the left side is $2z+y(z-1+w(z))$, nondecreasing in $y$ and hence bounded by its value at $t$. For $z<t$ it is $2z(1+y)<2$.

To check all triangles in this body, order their heights $x\le y\le z$. By centering, the largest possible absolute doubled area is

$$
\tfrac12\big((z-y)w(x)+(z-x)w(y)+(y-x)w(z)\big).
$$

Subtracting the value of the bracket at $x=0$ gives $(z-y)(w(x)-1)-x(w(y)+w(z))\le0$, since $w(x)-1\le x$ and $w(y)+w(z)\ge1-y\ge z-y$. The case $x=0$ is exactly (1). Hence $ABC$ is largest, and only its base lies on the boundary, since the two other sides pass through interior points at height $t$.

## Optimality

For an arbitrary normalized body put $D=f-w$. We have $D\le0$ below $t$. On $[t,1]$ subtract the equality for $w$ at the paired heights from (1) for $f$, taking the heights in increasing order. This gives $s(y)D(y)+yD(s(y))\le0$. Since $s'(y)=-y/s(y)$,

$$
\int_t^1D(y)\thinspace dy\le-\int_t^1\frac{y}{s(y)}D(s(y))\thinspace dy
=-\int_t^1D(z)\thinspace dz.
$$

Thus the centered body attains the maximum. An antiderivative of $2s(y)/R$ is $\arcsin(y/\sqrt R)+ys(y)/R$, giving integral $\pi/2-2\arctan t$ from $t$ to one. Over the same interval $|1-y/m|$ integrates to $2m-1-t$. Adding $t+t^2/2$ from the lower piece and doubling gives the claimed ratio.

The [longer argument](manuscript.tex) details the polygonal comparison. In particular Jerónimo-Castro and Roldán-Pensado [4, Theorem 3] use the unrestricted assertion only on a pentagon. The valid pentagon inequality suffices there.

Lean verifies the boundary reduction, the upper bound, attainment, the integral and the strict comparison with $\sqrt5$. Discovered using GPT-6.2 Astra.

## References

1. P. Erdős, G. Purdy and E. G. Straus. [On a problem in combinatorial geometry](https://users.renyi.hu/~p_erdos/1982-09.pdf). *Discrete Mathematics* **40** (1982), 45–52.
2. E. G. Straus. [Some extremal problems in combinatorial geometry](https://doi.org/10.1007/BFb0062546). *Combinatorial Mathematics*, Lecture Notes in Mathematics **686** (1978), 308–312.
3. R. Fleischer, K. Mehlhorn, G. Rote, E. Welzl and C. Yap. [Simultaneous inner and outer approximation of shapes](https://doi.org/10.1007/BF01758852). *Algorithmica* **8** (1992), 365–389.
4. J. Jerónimo-Castro and E. Roldán-Pensado. [Line transversals to translates of a convex body](https://doi.org/10.1007/s00454-010-9293-9). *Discrete & Computational Geometry* **45** (2011), 329–339.
