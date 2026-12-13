# Disproof of Liu’s Conjecture 6.4 on weighted Erdős–Mordell bounds for an interior point

**Abstract.** Liu's proposed two-sided refinement of the Erdős–Mordell inequality fails on the upper side. An isosceles triangle and a point on its axis give a strict reversal at $k=3999/1000$. Two Pythagorean triples make the comparison rational after one squaring.

## The weighted inequality

Let $P$ be interior to a triangle $ABC$. Write $(R_1,R_2,R_3)=(PA,PB,PC)$, $(a_1,a_2,a_3)=(BC,CA,AB)$ and let $r_i$ be the perpendicular distances to the corresponding side lines. For $0<k<4$ put $w_i=\sqrt{a_i^2+kr_i^2}$. Liu [1, Conjecture 6.4] proposed that

$$
2\sum_i r_i\le\frac{2\sum_i(R_i+r_i)w_i}{\sum_i w_i}\le\sum_i R_i.
$$

We disprove the right-hand inequality. The left-hand inequality is a separate question.

## A rational configuration

Take

$$
A=(-1,0),\quad B=(1,0),\quad C=(0,84/13),\quad P=(0,60/11).
$$

Since $0<60/11<84/13$, the point lies strictly between the midpoint of $AB$ and the apex. The triples $(13,84,85)$ and $(11,60,61)$ give

$$
a_1=a_2=85/13,\quad a_3=2,\qquad
R_1=R_2=61/11,\quad R_3=144/143.
$$

The doubled area of $PBC$ is $PC$ since $B$ is one unit from the axis. Dividing by $BC$ and using symmetry gives $r_1=r_2=144/935$, while $r_3=60/11$.

Write $u=w_1=w_2$ and $v=w_3$. Then $R_1+r_1=5329/935$, $R_3+r_3=84/13$ and $\sum R_i=1730/143$. Multiplication by the positive denominator $2u+v$ reduces the proposed upper bound to

$$
\frac{118}{143}v\le\frac{16992}{12155}u.
$$

At $k=3999/1000$ the squared weights are

$$
u^2=\frac{791286207077}{18468003125},\qquad
v^2=\frac{74402}{605}.
$$

Both sides of the required comparison are positive, but

$$
\left(\frac{118v}{143}\right)^2-\left(\frac{16992u}{12155}\right)^2
=\frac{1360460663710552}{248048828672734375}>0.
$$

Thus the failure occurs strictly inside the proposed parameter interval.

Lean verifies the Cartesian interior test, the distance formulas and the contradiction to the upper bound, hence the negation of the conjunction. Discovered using GPT-6.2 Astra.

## Reference

1. J. Liu. [Refinements of the Erdös–Mordell inequality, Barrow’s inequality, and Oppenheim’s inequality](https://doi.org/10.1186/s13660-015-0947-2). *Journal of Inequalities and Applications* (2016), article 9, Conjecture 6.4, (6.6).
