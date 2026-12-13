# Disproof of Aichholzer et al.’s wheel-set conjecture for perfect matchings with prescribed crossings

**Abstract.** Twelve points in convex position admit 252 straight-line perfect matchings with exactly ten crossing pairs, compared with 176 for a regular eleven-gon and its center. Moving one point into the hull still gives 248. Thus the proposed wheel bound fails even among configurations with a single interior point.

## The conjectured maximum

For an integer $m\ge2$ take $n=2m$ distinct points in the plane, no three collinear. Count perfect matchings by the number of unordered pairs of edges crossing in their interiors. Aichholzer et al. [1, after Theorem 7] conjectured that at

$$
k=\binom{m-1}{2}=\frac{(n-2)(n-4)}8
$$

the maximum is $(2m-1)2^{m-2}$, attained by the regular wheel consisting of a regular $(2m-1)$-gon and its center. At $n=10$ their computations give the wheel a narrow lead over convex position, 72 to 70. At $n=12$, $k=10$ the comparison reverses.

| Configuration | Matchings with ten crossings |
| --- | ---: |
| $(i,i^2)$ for $0\le i\le11$ | 252 |
| $(i,2i^2)$ with $(1,2)$ moved to $(1,5)$ | 248 |
| Regular eleven-gon and center | 176 |

## Three orientation rules

For distinct labels $a,b,c$ write $\epsilon(a,b,c)$ for the sign of the oriented area determinant. It suffices to give the sign for increasing triples, extending by alternation.

On the parabola the determinant is $(b-a)(c-a)(c-b)$, always positive. Doubling the ordinates preserves these signs. Raising point $1$ by three increases the determinant when it is the first point of a triple. When it is the middle point the triple is $(0,1,c)$, with new determinant $c(2c-5)$. Thus only $(0,1,2)$ changes sign.

The moved point lies inside the triangle $0,2,11$, with positive barycentric coordinates $23/44,17/36,1/198$ in that order. Every other point $i$ is exposed by the tangent of slope $4i$, since the height of any other parabola point $j$ above that line is $2(j-i)^2$, and moving point $1$ only raises it. This is a barely-in wheel in the terminology of [3].

For the regular wheel put label zero at the center and the other points at angles $2\pi i/11$ on the unit circle. Every increasing hull triple is positive. The determinant at $(0,b,c)$ is $\sin(2\pi(c-b)/11)$, positive exactly when $c-b\le5$. None of the three rules gives a zero determinant.

## Counting

Edges $ab$ and $cd$ cross precisely when

$$
\epsilon(a,b,c)\ne\epsilon(a,b,d)
\quad\text{and}\quad
\epsilon(c,d,a)\ne\epsilon(c,d,b).
$$

For a set $S$ of unused labels, a list $E$ of chosen edges and current crossing count $j$, define $C(\varnothing,E,j)=\mathbf1_{j=10}$. Otherwise take $a=\min S$ and compute

$$
C(S,E,j)=\sum_{b\in S\setminus\lbrace a\rbrace}
C(S\setminus\lbrace a,b\rbrace,E\cup\lbrace ab\rbrace,j+c(ab,E)),
$$

where $c(ab,E)$ counts members of $E$ crossing $ab$. The partner of $a$ determines exactly one branch, and every crossing is counted on insertion of the later edge. Starting with all labels, no edges and $j=0$, the recursion visits $11\cdot9\cdot7\cdot5\cdot3=10{,}395$ matchings per rule and gives the table above. The convex count also follows from the Touchard–Riordan formula [2].

Lean verifies the sign rules from real coordinates, the three counts and the failure of both the proposed upper bound and wheel maximality. The true maximum at twelve points is undetermined here. Discovered using GPT-6.2 Astra.

## References

1. O. Aichholzer, R. Fabila-Monroy, P. Kindermann, I. Parada, R. Paul, D. Perz, P. Schnider and B. Vogtenhuber. [Perfect matchings with crossings](https://doi.org/10.1007/s00453-023-01147-7). *Algorithmica* **86** (2024), 697–716.
2. J. Riordan. [The distribution of crossings of chords joining pairs of 2n points on a circle](https://doi.org/10.1090/S0025-5718-1975-0366686-9). *Mathematics of Computation* **29** (1975), 215–222.
3. A. Pilz, E. Welzl and M. Wettstein. [From crossing-free graphs on wheel sets to embracing simplices and polytopes with few vertices](https://doi.org/10.4230/LIPIcs.SoCG.2017.54). *SoCG 2017*, LIPIcs **77**, article 54.
