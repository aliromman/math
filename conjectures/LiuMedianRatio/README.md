# Disproof of Liu’s Conjecture 1 on the median refinement of the Erdős–Mordell inequality

**Abstract.** Liu proposed a lower bound for the Erdős–Mordell ratio in terms of the circumradius and the sum of the medians. A thin obtuse triangle gives a counterexample. Rational bounds on the distances separate the two sides by more than $0.05$.

## The conjecture

For an interior point $P$ of a triangle $ABC$, let $r_a,r_b,r_c$ be its perpendicular distances to the lines $BC,CA,AB$. Write $a,b,c$ for the corresponding side lengths, $m_a,m_b,m_c$ for the medians and $R$ for the circumradius. The Erdős–Mordell inequality bounds the ratio on the left below by two. Liu [1, Conjecture 1] proposed

$$
\frac{PA+PB+PC}{r_a+r_b+r_c}
\ge \frac{4R(m_a+m_b+m_c)}{a^2+b^2+c^2}.
$$

Although the paper studies acute triangles, equation (68) allows every triangle.

## A point near the longest side

Take $A=(0,0)$, $B=(9,0)$, $C=(4,0.1)$ and $P=(4,0.001)$. All decimals below are exact rationals. The foot $(4,0)$ lies strictly between $A$ and $B$, and $P$ lies strictly between that foot and $C$, so $P$ is interior.

The long base makes the circumradius large. Indeed $a^2=25.01$, $b^2=16.01$ and $c=9$, so $c^2>a^2+b^2$. The area is $0.45$, giving $R=abc/(4\cdot0.45)=5ab$. The horizontal projections of the three medians have lengths $6.5,7,0.5$. Since $a\ge5$ and $b\ge4$, we obtain

$$
\frac{4R(m_a+m_b+m_c)}{a^2+b^2+c^2}
\ge\frac{5600}{122.02}>45.89.
$$

On the other hand $PA+PB+PC\le4.001+5.001+0.099=9.101$. The triangles $PBC$ and $PCA$ have doubled areas $5\cdot0.099$ and $4\cdot0.099$, since $PC$ is vertical. Thus $r_a=0.495/a$, $r_b=0.396/b$ and $r_c=0.001$. Using $a\le5.01$ and $b\le4.01$ now gives

$$
\frac{PA+PB+PC}{r_a+r_b+r_c}
\le\frac{9.101}{0.495/5.01+0.396/4.01+0.001}<45.84.
$$

The strict separation disproves the proposed inequality. Lean checks strict interiority and the comparison from the Cartesian distance formulas. Discovered using GPT-6.2 Astra.

## Reference

1. J. Liu. [An improved result of a weighted trigonometric inequality in acute triangles with applications](https://doi.org/10.7153/jmi-2020-14-11). *Journal of Mathematical Inequalities* **14** (2020), 147–160, p. 158, Conjecture 1, (68).
