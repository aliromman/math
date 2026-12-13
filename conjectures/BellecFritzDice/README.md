# Solution to Bellec and Fritz’s attainment question for the Beat the Average game

**Abstract.** For $m\ge3$ independent rolls of the same atomless nonnegative die, the probability that the first roll lies below the sample mean ranges over exactly $(1/m,(m-1)/m)$. The upper bound is strict for every real-valued die. In particular no continuous law attains the three-roll supremum $2/3$ of Bellec and Fritz [1].

## Strict endpoints

Write $\bar X$ for the mean of the independent, identically distributed rolls $X_1,\ldots,X_m$. With three rolls the event $X_1<\bar X$ is precisely $2X_1<X_2+X_3$. Bellec and Fritz proved strictness for laws with an atom and asked after Theorem 1.5 whether an atomless die could attain the supremum.

Let $N$ count the rolls strictly below $\bar X$. Always $N\le m-1$, and symmetry gives

$$
m\Pr(X_1<\bar X)=\mathbb E N.
$$

To force strict inequality it suffices to find an event of positive probability on which two rolls exceed the mean. For a nonconstant law choose two support points $a<b$. At $(a,b,\ldots,b)$ the last $m-1$ coordinates all exceed the mean. These strict inequalities persist on a product of open intervals around the point. Each interval has positive mass, so independence gives the required event. For a constant law $N=0$ directly.

If the law is atomless, conditioning on the other rolls shows that $X_1=\bar X$ has probability zero. Applying the upper bound to the negated rolls gives $\Pr(X_1<\bar X)>1/m$.

## Realizing every intermediate value

Use the digit construction attributed to Will Sawin by Bellec and Fritz [1, Proposition 3.3]. Fix $0<q<1$ and let $D_j$ be independent Bernoulli digits with probability $q$ of one. Take

$$
X=\sum_{j=0}^{\infty}\frac{D_j}{(m+2)^j}.
$$

This bounded nonnegative die has no atoms. Indeed, in units of any digit the entire subsequent tail is at most $1/(m+1)$, so the expansion is unique. A prescribed prefix of length $r$ has probability at most $\max(q,1-q)^r$.

Read the $m$ expansions together. At the first mixed column, remove the common prefix and rescale to give the current digit weight one. If $h$ digits are ones, the mean lies between $h/m$ and $h/m+1/(m+1)$. Since $1\le h\le m-1$, every zero lies below the mean and every one above it.

A column is constant with probability $q^m+(1-q)^m<1$. By independence there is almost surely a first mixed column. A given column is mixed with a zero in the first row with probability $1-q-(1-q)^m$. Summing over the possible lengths of the common prefix gives

$$
\Pr(X_1<\bar X)=\frac{1-q-(1-q)^m}{1-q^m-(1-q)^m}.
$$

The first-order terms at zero and one give limits $(m-1)/m$ and $1/m$, respectively. Continuity supplies every intermediate probability. For $m=3$ the ratio simplifies to $(2-q)/3$, so $q=1/5$ gives exactly $3/5$.

**Formal verification.** Lean proves the strict bounds for real laws with atomlessness required only for the lower bound. It constructs the digit laws, computes their probabilities and proves the exact range for atomless nonnegative laws at each $m\ge3$. Discovered using GPT-6.2 Astra.

## Reference

1. P. C. Bellec and T. Fritz. [On maximizing the probability of a linear inequality between iid random variables](https://doi.org/10.1080/00029890.2026.2702871). *American Mathematical Monthly*, online 7 August 2026. Preprint under the title [Optimizing over iid distributions and the Beat the Average game](https://arxiv.org/abs/2412.15179), Theorem 1.5, Proposition 3.3 and §5.2.
