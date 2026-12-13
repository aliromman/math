# Campbell’s coupon-collection conjecture and a reversal at the first possible draw count

**Abstract.** In four draws, collecting two copies of both types is less likely than collecting one copy of all three types. This disproves Campbell’s conjecture. The ratio against the proposed ordering grows like $\sqrt{ek/(2\pi)}$ along a family of examples. For fixed goals with at least two types and two copies, the proposed ordering eventually holds strictly.

Draw independently and uniformly from $k$ coupon types. Write $P(m,k;T)$ for the probability of at least $m$ copies of every type after $T$ draws. Campbell [1, §6] conjectured that for positive integers $m,k$ with $m\ge k-1$ and $T\ge km$,

$$
P(m,k;T)\ge P(m-1,k+1;T).
$$

## Four draws and five

For $m=k=2$ and $T=4$, success requires two occurrences of each type. There are $\binom42=6$ successful words out of 16. In the three-type game exactly one type must occur twice, giving $3\cdot4!/2!=36$ successful words out of 81. Thus

$$
P(2,2;4)=3/8<4/9=P(1,3;4).
$$

One more draw reverses the comparison. The binary counts must be two and three, giving $2\binom52=20$ words. Inclusion–exclusion gives $3^5-3\cdot2^5+3=150$ ternary words containing every type. Hence $P(2,2;5)=5/8>50/81=P(1,3;5)$.

## Growing goals

Take $m=k$ and $T=k^2$. The first game requires the unique occupancy profile with every count equal to $k$. The second requires $k-1$ copies of each of $k+1$ types, leaving exactly one extra coupon. Its type can be chosen in $k+1$ ways. Dividing the two multinomial counts and accounting for the different alphabet sizes gives

$$
\frac{P(k-1,k+1;k^2)}{P(k,k;k^2)}
=\frac{(k+1)k^k}{k!}\left(\frac{k}{k+1}\right)^{k^2}
\sim\sqrt{\frac{ek}{2\pi}}.
$$

Indeed Stirling’s formula gives $k^k/k!\sim e^k/\sqrt{2\pi k}$, while $k^2\log(1+1/k)=k-1/2+o(1)$. The reversal is therefore unbounded.

## Fixed goals

Fix any $m,k\ge2$. Failure in the first game requires a type with count $j<m$. For $T\ge1$ a union bound gives at most

$$
k\sum_{j=0}^{\min(m-1,T)}\binom Tj(k-1)^{T-j}\le kmT^m(k-1)^T
$$

failed words. In the second game it suffices to miss one specified type, an event of probability $(k/(k+1))^T$. Consequently

$$
\frac{1-P(m,k;T)}{1-P(m-1,k+1;T)}
\le kmT^m(1-1/k^2)^T\longrightarrow0.
$$

Thus $P(m,k;T)>P(m-1,k+1;T)$ for all sufficiently large $T$, even without $m\ge k-1$.

**Formal verification.** Lean counts equiprobable words, verifies both small comparisons, proves the exact ratio and its normalized limit, and establishes eventual strict comparison for each fixed $m,k\ge2$.

## Reference

1. P. J. Campbell. [Games of chance with multiple objectives](https://doi.org/10.1007/s00184-006-0112-5). *Metrika* **66** (2007), 305–313, §6, p. 311.
