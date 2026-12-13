# Proof of the Nagaev–Chebotarev conjecture on the exact binomial–Poisson distance at mean one

**Abstract.** For every positive integer $n$ and every common mean $0\le r\le1$, the Kolmogorov distance between the binomial and Poisson laws is attained at zero. This proves equation (84) of Nagaev and Chebotarev [1] at mean one and extends the exact range $r\le2-\sqrt2$ of Adell, Anoz and Lekuona [2].

**Theorem.** Let $d_K$ denote the supremum of the absolute difference of the distribution functions over real thresholds. For any integer $n\ge1$ and $0\le r\le1$,

$$
d_K\bigl(\operatorname{Bin}(n,r/n),\operatorname{Pois}(r)\bigr)
=e^{-r}-(1-r/n)^n.
$$

In particular at $r=1$, $n d_K\to1/(2e)$, since $n\log(1-1/n)=-1-1/(2n)+O(n^{-2})$. This limit also follows from [2, Corollary 1.5]. The comparison at fixed success probability in [1, equation (82)] is a separate question.

## Two thresholds suffice

Write $B_j,P_j$ for the two masses and $D_j=\sum_{i=0}^j(B_i-P_i)$. Put $q=1-r/n$. The case $r=0$ is immediate. For $n\ge2$ we have $D_0=q^n-e^{-r}\le0$ and $B_1\ge P_1$, since

$$
(n-1)\log(1/q)\le(n-1)r/(n-r)\le r.
$$

For $3\le j\le n$ the arithmetic mean of $n,n-1,\ldots,n-j+1$ is at most $n-1\le nq$. By the arithmetic–geometric mean inequality,

$$
\frac{B_j}{P_j}=e^r q^n\frac{n(n-1)\cdots(n-j+1)}{(nq)^j}\le1.
$$

For $j>n$ the binomial mass vanishes. Thus $D_1\ge D_0$ and $D_j$ decreases weakly to zero from $j=2$ onward. It remains to prove $D_1,D_2\le-D_0$, regardless of the sign of $B_2-P_2$.

## A common bound for the two comparisons

For $0\le z<1$,

$$
-\log(1-z)-z\ge\frac{3z^2}{6-4z}.
$$

The difference vanishes at zero and has derivative $4z^3/((1-z)(6-4z)^2)$. Taking $z=r/n$ gives $e^{-r}/q^n\ge e^y\ge v$, where $y=3r^2/(6n-4r)$ and $v=1+y+y^2/2$. Substituting the first three masses, the two desired comparisons follow respectively from

$$
2q^2+rq\le q^2(2+r)v,
$$

$$
4q^2+2rq+(1-1/n)r^2\le q^2(4+2r+r^2)v.
$$

For an explicit algebraic check set $A=1/r=1+a$, $n=2+b$, $X=An-1$ and $C=6An-4$. Then $q=X/(An)$ and $y=3/(AC)$. Clearing positive factors in the two differences gives, respectively,

$$
X(2A+1)(6AC+9)-2A^2C^2,
$$

$$
X^2(4A^2+2A+1)(6AC+9)-2A^2C^2(nA^2+2An-2A-1).
$$

Both have nonnegative coefficients in $a,b$. For ease of checking, the rows below give the coefficients in ascending powers of $a$ for each power of $b$.

| Power of b | First polynomial | Second polynomial |
|---|---|---|
| 0 | 43, 176, 220, 96 | 15, 318, 1520, 3304, 3824, 2304, 576 |
| 1 | 87, 285, 318, 120 | 90, 910, 3372, 6408, 6736, 3744, 864 |
| 2 | 36, 108, 108, 36 | 111, 792, 2439, 4098, 3924, 2016, 432 |
| 3 | 0 | 36, 216, 576, 864, 756, 360, 72 |

Finally, for $n=1$ the largest positive cumulative difference occurs at one. The comparison with the deficit at zero becomes $(2-r)e^r\le2+r$. In the exponential series the tail from degree three is at most $r^3/4$, since the first term is $r^3/6$ and subsequent ratios are at most $1/4$. Multiplying $1+r+r^2/2+r^3/4$ by $2-r$ gives $2+r-r^4/4$, as required.

**Formal verification.** Lean uses the binomial and Poisson measures and all real thresholds. It checks the mass estimates and polynomial inequalities, proves the finite identity throughout $[0,1]$ and derives the scaled limit at mean one. Discovered using GPT-6.2 Astra.

## References

1. S. Nagaev and V. Chebotarev. [On approximation of the tails of the binomial distribution with these of the Poisson law](https://doi.org/10.3390/math9080845). *Mathematics* **9** (2021), 845, §6.
2. J. A. Adell, J. M. Anoz and A. Lekuona. [The Kolmogorov distance between the binomial and Poisson laws: Efficient algorithms and sharp estimates](https://doi.org/10.1155/2009/965712). *Journal of Inequalities and Applications* (2009), article 965712.
