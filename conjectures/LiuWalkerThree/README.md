# Proof of Liu’s Conjecture 3 on Walker’s inequality with triangle-excess weights

**Abstract.** Liu's triangle-excess version of Walker's inequality holds for every real $k\ge-3$ in every non-obtuse triangle. Clearing denominators at $k=-3$ yields a factorization in which the triangle inequality and the angle condition enter separately.

## The conjecture

**Theorem.** For positive side lengths $a,b,c$ of a non-obtuse triangle,

$$
\sum_{\mathrm{cyc}}(a-b)(a-c)(b^2+c^2-a^2)(b+c-a)^k\ge0
\qquad(k\in\mathbb R,\ k\ge-3).
$$

The bases are all positive by the strict triangle inequalities. This proves Conjecture 3 of Liu [1, (7.5)], who established the unweighted case in Corollary 12. For the later question about weights $a^m(b+c-a)^n$ [2, Open Problem 1], it gives the range $m=0$, $n\ge-3$.

## Proof

Order $a\le b\le c$ by symmetry. Write $d=b-a$, $t=a+b-c$ and $Q=a^2+b^2-c^2$. We have $d\ge0$, $t>0$ and $Q\ge0$. The term at $c$ is $(c-a)(c-b)Qt^k\ge0$. With

$$
A=(c-a)(b^2+c^2-a^2),\qquad B=(c-b)(c^2+a^2-b^2),
$$

the other two terms add to $d[A(c+d)^k-B(c-d)^k]$. Since $A,B\ge0$ and $c+d\ge c-d>0$, the larger base is attached to the positive term. It therefore suffices to compare at the smallest exponent.

At $k=-3$ the required numerator is $A(c-d)^3-B(c+d)^3$. To see its sign, put

$$
E=t^2(2c-a-b)+4(a+b)(c-a)(c-b).
$$

Expanding and collecting the terms divisible by $Q$ gives

$$
A(c-d)^3-B(c+d)^3
=d\bigl(t^3(c^2+d^2)+2QE\bigr).
$$

Each displayed factor is nonnegative, since $2c\ge a+b$. Dividing by $(c-d)^3(c+d)^3$ gives $A(c+d)^{-3}\ge B(c-d)^{-3}$. Multiplying by the ordered factors $(c+d)^{k+3}\ge(c-d)^{k+3}$ proves the comparison for every $k\ge-3$. This also covers repeated side lengths, as we never divide by a side difference.

Lean checks the polynomial identity, the passage to real exponents and the inequality under the weak squared-side conditions, including the right-triangle case. Discovered using GPT-6.2 Astra.

## References

1. J. Liu. [Further generalization of Walker’s inequality in acute triangles and its applications](https://doi.org/10.3934/math.2020428). *AIMS Mathematics* **5** (2020), 6657–6672, §7.
2. J. Liu. [Inequalities concerning the circumradius, inradius and semiperimeter of a non-obtuse triangle](https://doi.org/10.28919/aia/8682). *Advances in Inequalities and Applications* (2024), article 1, §§2, 5.
