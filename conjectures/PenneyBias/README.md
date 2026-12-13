# Disproof of Drexel, Peng and Richey’s Conjecture 1 on bias monotonicity in Penney’s ante

**Abstract.** The race between $1100$ and $000$ has a tie at a bias $r\approx0.4508661$. For each length cap $n\ge4$, the number of ordered pairs favoring the longer word is strictly greater just to the right of $r$ than at $r$. This disproves Conjecture 1 of Drexel, Peng and Richey [1].

## The count

Toss independent bits with probability $p$ of a one. Let $N_n(p)$ count ordered pairs $(v,w)$ of binary words of lengths at most $n$ for which $v$ is longer and the probability that $v$ first appears strictly before $w$ exceeds $1/2$. Simultaneous completion is a loss for $v$. Allowing the empty word makes no difference, since it occurs at time zero.

The conjecture asserts that for all sufficiently large $n$, $N_n$ is nonincreasing on $(0,1/2)$. We find one $r$ in this interval such that for each $n\ge4$ there is a $\delta_n>0$ with

$$
N_n(q)>N_n(r)\qquad(r<q<r+\delta_n<1/2).
$$

## A race with a crossing

For $0<p\le1/2$ take $v=1100$, $w=000$, $t=1-p$ and $u=pt$. Until the race ends, retain the longest suffix that is a prefix of either word. Let $a,b$ be the win probabilities in states $1,11$ respectively. From $11$, wait for the next zero, which occurs almost surely. One more bit wins or returns the process to $1$. Thus $b=t+pa$.

From $00$ the chance is $pa$, and from $0$ it is $p(1+t)a$. Conditioning on one bit from $1$ now gives $a=tp(1+t)a+pb$, which reduces to $t(1-u)a=pt$. Thus $a=p/(1-u)$. Starting with no bits, the win probability is

$$
pa+tp(1+t)a=\frac{p^2+pu+u^2}{1-u}.
$$

At $p=1/2$ this is $7/12$. The sign of its excess over $1/2$ is the sign of $2(p^2+pu+u^2)+u-1$. Both $p$ and $u$ increase strictly on $[0,1/2]$, so this expression increases continuously from $-1$ to $1/8$. Its unique zero is the required $r$.

## Why the other races cannot cancel the increase

Each pair counted at $r$ has win probability greater than $1/2$ by some finite time, since the finite-time events increase to the win event. That finite probability is a polynomial in the bias, obtained by summing the probabilities of successful bit strings. It stays above $1/2$ on a neighborhood of $r$.

For a fixed cap only finitely many pairs are counted. Intersect their neighborhoods. All those pairs persist, while $(1100,000)$ is absent at the tie and enters immediately to the right. This proves the assertion. The strict threshold is essential to the comparison at the tie.

**Formal verification.** Lean defines the eventual win probability as the supremum over finite horizons. It derives the race probability and proves the common crossing with a right neighborhood allowed to depend on $n$. Discovered using GPT-6.2 Astra.

## Reference

1. M. Drexel, X. Peng and J. Richey. [Word length, bias and bijections in Penney’s ante](https://doi.org/10.37236/13609). *Electronic Journal of Combinatorics* **32** (2025), P4.57, Conjecture 1, p. 2.
