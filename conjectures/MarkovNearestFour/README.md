# Proof of the Evans–Veselov–Winn Location of 4 conjecture for Markov polynomials

**Abstract.** At every reduced slope $1<a<b$, the first lattice line above the sloping edge of the Markov Newton polygon carries a single coefficient, equal to four. A weighted substitution turns the question into a calculation with the first two coefficients of a polynomial. The weights evolve by the Euclidean algorithm.

## The location of four

Let $P_{a,b}(u,v)$ be the Markov numerator of [1, §3] with $w=1$. Its homogeneous version has degree $a+b-1$, so $[u^iv^j]P_{a,b}$ retains the coefficient at $w$-exponent $a+b-1-i-j$.

**Theorem.** If $1<a<b$ are coprime integers, there is exactly one pair of nonnegative integers $(i,j)$ with $bi+aj=ab+1$, and

$$
[u^iv^j]P_{a,b}=4.
$$

Indeed, any such pair has $i<a$ and $j<b$ since neither $a$ nor $b$ divides one. Reduction modulo $a$ then determines $i$ uniquely. To see existence, write $b/a$ as a finite continued fraction with $k$ positive partial quotients and penultimate convergent $p/q$. The determinant identity gives $bq-ap=(-1)^k$. Thus $(i,j)=(q,b-p)$ for even $k$ and $(a-q,p)$ for odd $k$. These are precisely the locations in Conjecture 8.4 of [1]. For example $13/18$ gives $(8,7)$.

Evans, Veselov and Winn proved the Pell case $a/b=n/(n+1)$ [1, Theorem 9.1]. The saturation theorem [2] concerns positivity throughout the Newton polygon. Here the issue is the exact value.

## Proof

For a vector $p=(c,d)$ put $D_p=u^cv^d$ and $L=1+u+v$. The initial Farey endpoints $(1,0),(0,1)$ and their sum have numerators $1,1,u+v$. For endpoints $p,q$ and middle $r=p+q$, retaining $p$ gives the new middle $s=p+r$ with

$$
P_s=LP_pP_r-D_pP_q.
$$

We use the equivalent exchange $P_qP_s=D_qP_p^2+P_r^2$. Indeed the difference $D_qP_p^2+D_pP_q^2+P_r^2-LP_pP_qP_r$ is initially zero and is multiplied by $D_p$ on passing from $(p,q,r)$ to $(p,r,s)$.

Specialize $u=z^b$, $v=z^a$. Write $F_p=P_p(z^b,z^a)$, $w_p=bc+ad$, $h_p=|bc-ad|$, and $G_p=z^{-(w_p-h_p)/2}F_p$. Along the path to $(a,b)$ we claim that $G_p$ is a polynomial with the following residues.

| $h_p$ | $G_p\bmod z^2$ |
| --- | --- |
| $>1$ | $1$ |
| $1$ | $1+z$ |
| $0$ | $2+4z$ |

Initially these polynomials are $1,1,1+z^{b-a}$. At each step $p,r$ straddle the target. Their positive distances $d=h_p$, $e=h_r$ are coprime, since the two vectors form a unimodular basis and $(a,b)$ is primitive. We have $h_q=d+e$ and $h_s=|d-e|$. The successive endpoint distances therefore follow subtractive Euclid until the middle reaches the target.

In the exchange $F_qF_s=z^{w_q}F_p^2+F_r^2$ the two terms on the right have initial exponents $w_r-d$ and $w_r-e$. Removing the smaller power gives

$$
G_qG_s=A^2+z^{|d-e|}B^2,
$$

where $A$ is the normalized polynomial of the larger distance and $B$ the other. Since $G_q\equiv1\bmod z^2$, division introduces no negative powers and preserves the first two coefficients. If $d\ne e$ the larger distance exceeds one, so the linear coefficient is one precisely when $|d-e|=1$. If $d=e$, both distances are one. The sum of the squares then starts with $2+4z$. This proves the table.

At the target the removed power is $z^{ab}$. The coefficient at $z^{ab+1}$ is four, and the uniqueness above identifies the monomial contributing it.

Lean verifies the exchange, the induction, the extraction of the coefficient and both continued-fraction parities. Discovered using GPT-6.2 Astra.

## References

1. S. J. Evans, A. P. Veselov and B. Winn. [Arithmetic and geometry of Markov polynomials](https://amj.math.stonybrook.edu/Articles/250708-Winn/index.html). *Arnold Mathematical Journal* **12** (2026), no. 3, §§3, 8–9.
2. S. J. Evans. [Saturation of Markov polynomials](https://arxiv.org/abs/2604.18333). arXiv:2604.18333 (2026).
