# Disproof of Weinberger and Shayevitz’s Conjecture 1 on greedy dictatorship for the binary erasure channel

**Abstract.** At erasure probability $3/4$, a one-bit majority rule on twelve positions beats the first surviving bit for every message length $n\ge12$. The normalized mean guessing ranks are at most $0.7816$ for majority and at least $0.7817$ for the greedy rule. This uniform gap disproves Conjecture 1 of Weinberger and Shayevitz [1].

## One bit of help

A helper sees a uniform binary word of length $n$ through independent erasures and sends one bit. Given the bit, the guesser lists the possible words in decreasing order of posterior probability. The conjecture says that sending the first surviving bit, or a fair coin if none survives, attains the same limiting upper ratio as the best deterministic one-bit rule for every erasure probability and positive moment of the guessing rank.

We use the first moment, normalized by the unaided mean rank $(N+1)/2$ for $N=2^n$. The argument bounds how much a helper can improve this mean using only the second moment of its expected sign.

## From ranks to signs

Write $z(x)$ for the conditional expectation of the helper’s sign in $\lbrace-1,1\rbrace$ given input $x$. For independent uniform words $X,Y$ and a score $w$ put

$$
r_w(x)=\mathbb E_Y\operatorname{sgn}(w(x)-w(Y)),\qquad
A(z,w)=\mathbb E_X[z(X)r_w(X)].
$$

Guess higher scores first on a positive sign and reverse the order on a negative sign. Average ties uniformly. If $B,H,T$ words score below, above and equal to $x$, the two mean ranks are $H+(T+1)/2$ and $B+(T+1)/2$. Weighting them by $(1+z(x))/2$ and $(1-z(x))/2$, and using $r_w(x)=(B-H)/N$, gives the normalized cost

$$
1-\frac{N}{N+1}A(z,w).
$$

The optimal score is $z$ itself. Indeed, exchanging $X$ and $Y$ expresses $2A(z,w)$ as the expectation of $(z(X)-z(Y))\operatorname{sgn}(w(X)-w(Y))$, maximized at $w=z$.

For three real numbers $a,b,c$, the cyclic sum of $\operatorname{sgn}(a-b)\operatorname{sgn}(a-c)$ equals one unless all three agree, when it is zero. Applying this to three independent scores gives $3\mathbb E[r_w(X)^2]\le1$. Cauchy–Schwarz yields

$$
A(z,w)^2\le\mathbb E[z(X)^2]/3.
$$

## Greedy versus majority

For the greedy rule, prepending a bit of sign $b$ changes the expected sign to $b/4+3z(x)/4$. Averaging over the independent unbiased bit shows that its mean square satisfies $M_{n+1}=1/16+9M_n/16$, with $M_0=0$ by the fair coin convention. Thus $M_n\le1/7$ and $A(z,z)\le1/\sqrt{21}$. The greedy cost is at least $0.7817$ at every length.

Now inspect only the last twelve positions. Send a positive sign if at least as many ones as zeros survive, including ties. Score a guess by its number of ones in those twelve positions. Given $j$ input ones, the surviving counts $U_j,V_j$ are independent binomials with parameters $(j,1/4)$ and $(12-j,1/4)$. Put $p_j=\binom{12}j/2^{12}$. The alignment for this score is

$$
A=\sum_{j=0}^{12}p_j\bigl(2\Pr(U_j\ge V_j)-1\bigr)
\sum_{i=0}^{12}p_i\operatorname{sgn}(j-i)
=\frac{3845275777343}{17592186044416}.
$$

For example, the probability in the sum is obtained by adding $\binom ju\binom{12-j}v3^{12-u-v}/4^{12}$ over $0\le u\le j$ and $0\le v\le\min(u,12-j)$. The remaining input bits affect neither score nor sign. Hence for all $n\ge12$ the cost is at most $1-(4096/4097)A<0.7816$. An optimal order can only improve it. The gap of at least $1/10000$ therefore persists under the two limit superiors.

**Formal verification.** Lean computes the fraction by a recurrence tracking the difference of the two input weights and the observed vote margin. It bounds the per-length optimum over deterministic helpers, proves the finite gap and disproves the universal asymptotic equality. Discovered using GPT-6.2 Astra.

## Reference

1. N. Weinberger and O. Shayevitz. [Guessing with a bit of help](https://doi.org/10.3390/e22010039). *Entropy* **22** (2020), 39, equations (5) and (99), §6.1, Conjecture 1.
