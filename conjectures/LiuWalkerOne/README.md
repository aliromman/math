# Proof of Liu’s Conjecture 1 on Walker’s inequality with side-power weights

**Abstract.** We prove Liu's side-power form of Walker's inequality for all real exponents $k\le4$, including right triangles. Two comparisons with the same nonnegative difference control the only potentially negative summand at exponent four.

## The side-power inequality

**Theorem.** If $a,b,c$ are the sides of a non-obtuse triangle and $k\le4$ is real, then

$$
\sum_{\mathrm{cyc}}(a-b)(a-c)(b^2+c^2-a^2)a^k\ge0.
$$

This proves Liu's Conjecture 1 [1, (7.3)]. The case $k=2$ gives Walker's inequality via [1, (7.1)]. Liu proved $k=1$ and $k=0$ in Corollaries 11 and 12. In the later two-parameter problems [2, (5.1)–(5.2)], the theorem gives the range $n=0$, $m\le4$.

## Proof

The cyclic sum is symmetric because each summand is symmetric in the other two sides. Order them as $a\le b\le c$. Every squared-side factor is nonnegative by the cosine law, so only the term at $b$ can be negative. After removing the common factor $b-a$ from the first two terms, it suffices to show

$$
a^k(c-a)(b^2+c^2-a^2)\ge b^k(c-b)(c^2+a^2-b^2).
$$

We compare the two factors separately, attaching the square of the corresponding side to each. Indeed put $D=(b^2-a^2)(a^2+b^2-c^2)\ge0$. Expansion gives

$$
a^2(c^2-a^2)-b^2(c^2-b^2)=D,
$$

$$
a^2(b^2+c^2-a^2)-b^2(c^2+a^2-b^2)=D.
$$

In the first identity divide by $c+a$ and use $(c+b)/(c+a)\ge1$ to obtain $a^2(c-a)\ge b^2(c-b)$. Multiplying by the comparison in the second identity is legitimate because all four factors are nonnegative. This proves the desired inequality at $k=4$.

For $k\le4$ we have $a^{k-4}\ge b^{k-4}>0$. Multiplying the left and right sides by their respective factors preserves the comparison. Restoring $b-a$ and the nonnegative term at $c$ finishes the proof.

Lean proves the inequality for positive real lengths with all three weak squared-side inequalities, then specializes to the strict hypotheses of the acute case. Discovered using GPT-6.2 Astra.

## References

1. J. Liu. [Further generalization of Walker’s inequality in acute triangles and its applications](https://doi.org/10.3934/math.2020428). *AIMS Mathematics* **5** (2020), 6657–6672, §7.
2. J. Liu. [Inequalities concerning the circumradius, inradius and semiperimeter of a non-obtuse triangle](https://doi.org/10.28919/aia/8682). *Advances in Inequalities and Applications* (2024), article 1, §§2, 5.
