# Proof of Liu’s Conjecture 2 on Walker’s inequality with side-sum weights

**Abstract.** We prove Liu's version of Walker's inequality with weights $(b+c)^k$ for all real $k\ge-10$ and all non-obtuse triangles. The ratio of the first two weights is controlled by two ninth-power inequalities, one adapted to large values of the longest side and the other to small values.

## The side-sum inequality

**Theorem.** If $a,b,c$ are the sides of a non-obtuse triangle, then

$$
\sum_{\mathrm{cyc}}(a-b)(a-c)(b^2+c^2-a^2)(b+c)^k\ge0
\qquad(k\in\mathbb R,\ k\ge-10).
$$

This proves Conjecture 2 of Liu [1, (7.4)]. Liu proved $k=0$ in Corollary 12. For the two-parameter question on $a^m(b+c)^n$ in [2, (5.2)], it gives $m=0$, $n\ge-10$.

## Reduction to the endpoint

By symmetry take $a\le b\le c$. If $b=c$, only the nonnegative term at $a$ can remain. Otherwise put $s=a+b$, $d=b-a$ and

$$
U=\frac{c-a}{c-b},\qquad
V=\frac{c^2+ds}{c^2-ds},\qquad
H=\frac{c+b}{c+a},\qquad r=\frac ba.
$$

All denominators are positive, since $c^2-ds=c^2-b^2+a^2>0$. The term at $c$ is nonnegative by $c^2\le a^2+b^2$. To offset the term at $b$ by that at $a$ it suffices, after factoring out $b-a$, to show $UV\ge H^{-k}$. Since $H\ge1$, the strongest comparison needed is $UV\ge H^{10}$.

## Two ninth-power estimates

For $x\ge1$ and $m>n>0$ write $A=(m+n)x+m-n$, $B=(m-n)x+m+n$. Then $(A/B)^m\le x^n$. Indeed $n\log x-m\log(A/B)$ vanishes at one and has derivative

$$
\frac{n(m^2-n^2)(x-1)^2}{xAB}\ge0.
$$

We apply this twice. The dividing point for the two cases comes from clearing denominators in the next two comparisons with $H$.

**When $8c\ge5s$**, we have $H\le(5+13r)/(13+5r)$, since the difference of the cross products after substituting $r=b/a$ is $d(8c-5s)$. Taking $(m,n)=(9,4)$ gives $H^9\le r^4$. Also

$$
U\ge r^2H,\qquad V\ge r^2.
$$

Each comparison reduces, on clearing denominators, to $(b^2-a^2)(a^2+b^2-c^2)\ge0$. Hence $UV\ge r^4H\ge H^{10}$.

**When $8c<5s$**, we have $H\le(4+5U)/(5+4U)$, with cross-product difference $d(5s-8c)$ after clearing $c-b$. Taking $(m,n)=(9,1)$ gives $H^9\le U$. Finally $V\ge H$ since the cleared difference is $d[s(2c+s)-c^2]\ge0$, using $s>c$. Thus $UV\ge H^{10}$ in this case as well.

Lean verifies the two particular ninth-power estimates by polynomial expansion, the case split and the real-exponent inequality with weak squared-side bounds. This includes right triangles. Discovered using GPT-6.2 Astra.

## References

1. J. Liu. [Further generalization of Walker’s inequality in acute triangles and its applications](https://doi.org/10.3934/math.2020428). *AIMS Mathematics* **5** (2020), 6657–6672, §7.
2. J. Liu. [Inequalities concerning the circumradius, inradius and semiperimeter of a non-obtuse triangle](https://doi.org/10.28919/aia/8682). *Advances in Inequalities and Applications* (2024), article 1, §§2, 5.
