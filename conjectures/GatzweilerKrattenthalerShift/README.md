# Proof of a four-factor family for Gatzweiler and Krattenthaler’s Conjecture 4

**Abstract.** We give an infinite family of polynomial quotients of four shifted factors with a negative coefficient. The shift is $11s$, the largest denominator index is $10s$, and the coefficient of $q^{11s+3}$ is $-1$ whenever $s\ge2$ and $3\nmid s$. The four indices have greatest common divisor one.

## The positivity question

For integers $m\ge n\ge1$ and $a_1,\ldots,a_n\ge0$, Gatzweiler and Krattenthaler [1, Conjecture 4] asked whether every polynomial of the form

$$
\prod_{i=1}^n\left(\frac{1-q^{m+i}}{1-q^i}\right)^{a_i}
$$

has nonnegative coefficients. Stanton's example in [1] has $m<n$. Within the proposed range, CoPEER [3] already found a negative coefficient at degree $43$ for $m=22$, $n=21$. A five-factor construction followed [4]. We exhibit a family with only four nonzero exponents, all one.

**Theorem.** Let $s\ge2$ be an integer prime to three. Take $m=11s$, $n=10s$ and use indices $3,7s,9s,10s$. The quotient $P_s$ is a polynomial and $[q^{11s+3}]P_s=-1$. In particular

$$
P_2=\frac{(1-q^{25})(1-q^{36})(1-q^{40})(1-q^{42})}
{(1-q^3)(1-q^{14})(1-q^{18})(1-q^{20})}
$$

has coefficient $-1$ in degree $25$.

## Proof

The doubled indices $18s$ and $20s$ cancel two denominator factors. In the remaining quotient, split the exponents into progressions of step three. For $G_t=\sum_{i=0}^{t-1}q^{3i}$ we obtain

$$
P_s=(1+q^{9s})(1+q^{10s})
\left((1+q^{7s})G_{6s+1}-q^{11s+3}G_{s-1}\right).
$$

Indeed, writing $z=q^s$, multiplication of the bracket by $1-q^3$ gives

$$
(1+z^7)(1-q^3z^{18})-z^{11}(q^3-z^3)
=(1-q^3z^{11})(1+z^7+z^{14}).
$$

The last factor times $1-z^7$ is $1-z^{21}$. This proves polynomiality.

At degree $11s+3$, the positive progression can contribute only after shifts $0,7s,9s,10s$, since even the smallest double shift is $16s>11s+3$. The corresponding differences from the target are $11s+3,4s+3,2s+3,s+3$. None is a multiple of three. The negative progression starts at the target, so it contributes exactly $-1$. Finally $\gcd(7s,9s)=s$ and $\gcd(3,s)=1$, ruling out mere dilations.

The exponents are asymmetric and the family lies outside the positivity range $m>2n\lfloor n/2\rfloor-2$ of [2, Corollary 3.11]. The question about quotients of two Gaussian binomial coefficients is separate.

Lean checks the polynomial identity over $\mathbb R$, the negative coefficient for the stated family and the negation of Conjecture 4. The four-factor construction was discovered using GPT-6.2 Astra.

## References

1. M. Gatzweiler and C. Krattenthaler. [A positivity conjecture for a quotient of q-binomial coefficients](https://doi.org/10.1007/s11139-025-01285-2). *Ramanujan Journal* **69** (2026), article 13, (2) and Conjecture 4.
2. M. Gatzweiler, F. Levicán-Santibáñez and A. Yoshida. [Cyclotomic generating functions, empty weighted complete intersections and positivity](https://arxiv.org/abs/2603.22226v1). arXiv:2603.22226 (2026).
3. CoPEER. [Counterexample to fake Gaussian positivity](https://github.com/qqliu/CoPEER/blob/105523fdaf018b62eaf2883347724dfe79935611/mathematics/discoveries/entries/number-theory/fake-gaussian-positivity-counterexample.md). Revision 105523f.
4. 1337isnot1337. [Five-factor construction](https://github.com/1337isnot1337/solved-conjectures/issues/78). *Solved conjectures*, issue 78.
