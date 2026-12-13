# Disproof of the exponent-1/2000 case of Sun’s Conjecture 2.1

**Abstract.** At exponent $1/2000$ the first nine primes violate Sun's proposed upper bound for the mean of prime powers. Even the geometric mean exceeds the bound. Panaitopol's earlier example explains why small exponents work, and three rational comparisons certify an explicit choice.

## From the geometric mean to a small exponent

Let $p_k$ denote the prime of index $k$, starting with $p_1=2$. Sun [1, Conjecture 2.1] proposed that for all real $\alpha>0$ and integers $n\ge2\lceil\alpha\rceil^2+\lceil\alpha\rceil+6$,

$$
\frac1n\sum_{k=1}^n p_k^\alpha<\frac{p_n^\alpha}{1+\alpha}.
$$

At $\alpha=1$ this is Mandl's inequality. For $0<\alpha\le1$ the lower limit on $n$ stays at nine, even as $\alpha$ approaches zero.

Write $G$ for the geometric mean of the first nine primes. Panaitopol [2, p. 54] observed that $G>23/e$. Thus $G^\alpha$ and $23^\alpha/(1+\alpha)$ agree at zero, but their derivatives there satisfy $\log G>\log23-1$. For all sufficiently small positive exponents, therefore, even the geometric mean lies above the proposed bound.

## An explicit counterexample

Take $n=9$ and $\alpha=1/2000$. We have $p_9=23$ and

$$
P=G^9=2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23
=223092870.
$$

The arithmetic mean is at least $P^{1/18000}$. Raising the desired strict comparison of this lower bound with Sun's right side to the power $18000$ reduces it to

$$
P\left(\frac{2001}{2000}\right)^{18000}>23^9.
$$

The following inequalities follow by integer multiplication after clearing denominators.

$$
\left(\frac{2001}{2000}\right)^{80}\ge\frac{1301}{1250},
\qquad
\left(\frac{1301}{1250}\right)^{25}\ge\frac{125}{46},
\qquad
P\left(\frac{125}{46}\right)^9>23^9.
$$

Since $80\cdot25\cdot9=18000$, they prove the claim.

Lean verifies the prime enumeration, the threshold, the rational comparisons and the arithmetic–geometric mean argument. The counterexample concerns the real-exponent assertion and leaves the positive integer cases untouched. The explicit certificate was discovered using GPT-6.2 Astra.

## References

1. Z.-W. Sun. [Conjectures involving arithmetical sequences](https://arxiv.org/pdf/1208.2683v9#page=2). arXiv:1208.2683v9 (2013), p. 2, Conjecture 2.1 and Remark 2.1.
2. L. Panaitopol. [An inequality concerning prime numbers](https://nntdm.net/volume-05-1999/number-2/52-54/). *Notes on Number Theory and Discrete Mathematics* **5** (1999), no. 2, 52–54.
