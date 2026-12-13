# Disproof of Leander and Linusson’s Conjecture 2 on path correlation in randomly oriented fixed-edge graphs

Choose $m$ of the $\binom n2$ possible edges uniformly and orient each by an independent fair coin. For four distinct vertices $s,a,t,b$, let $A$ and $B$ be the events that there are directed paths from $s$ to $a$ and from $t$ to $b$, respectively. We show that their covariance is $-9/400$ when $(n,m)=(4,3)$. For every fixed $m\ge1$ it is asymptotic to $-m/n^4$ as $n\to\infty$.

Leander and Linusson [1] conjectured positive correlation of the two path **absence** events for all admissible $n,m$. Taking both complements preserves covariance. Their positivity theorem for fixed positive edge density and sufficiently large $n$ is consistent with both results here.

## Four vertices at half density

The $\binom63 2^3=160$ outcomes are equiprobable. Of these, $40$ contain $s\to a$. Each of the two possible paths of length two occurs in eight outcomes, including one with the direct arc. They cannot both occur with three edges. Each path of length three accounts for one further outcome, since it uses all three edges. Hence $A$ occurs $40+2(8-1)+2=56$ times, as does $B$.

For the joint event there are eight outcomes with both direct arcs, by choosing and orienting the last edge. If $s\to a$ alone is direct, the other path must go through $s$, through $a$, or through $s,a$ in that order. These give three outcomes, with three more by symmetry. With neither direct arc, both paths need at least two edges. A path of length three would use all the edges. Its two internal vertices are the other pair of terminals, so the only possible path between them would be a direct arc. Both paths must therefore have length two. Sharing an arc in the same direction leaves just the chains

$$
s\to t\to a\to b,\qquad t\to s\to b\to a.
$$

Thus the joint event occurs 16 times, and

$$
\operatorname{Cov}(\mathbf1_A,\mathbf1_B)
=\frac{16}{160}-\left(\frac{56}{160}\right)^2=-\frac9{400}.
$$

## The fixed-edge limit

Fix nonnegative integers $m,r$. Prescribe $r$ ordered pairs with $2r$ distinct endpoints, which may vary with $n$. Let $P_r$ be the probability that each pair is connected in the prescribed direction. We claim

$$
\lim_{n\to\infty}n^{2r}P_r=(m)_r,
$$

where $(m)_r$ is the falling factorial, zero for $r>m$. The paths need not be disjoint.

List the $m$ arcs in order, using $2m$ slots for tails and heads. Each oriented simple graph has $m!$ orders. For $m>0$ all but $O_m(n^{2m-1})$ of the $n^{2m}$ unrestricted lists have distinct entries. Each list with distinct entries is valid and represents a matching. In a matching the prescribed paths must be arcs, assigned injectively to $r$ of the $m$ positions in $(m)_r$ ways.

Suppose $m>r$. For each assignment there are $2m-2r$ free entries, giving $n^{2m-2r}+O_{m,r}(n^{2m-2r-1})$ completions with all entries distinct. The same error bound covers **all** favorable lists with a collision. Indeed, mark one occurrence of each prescribed endpoint. Some repeated pair has at least one unmarked slot, whose value is then determined by the other slot. There are boundedly many choices of marks and collision positions. Dividing by the valid list count proves the claim. When $m=r$ there are exactly $m!$ favorable lists, including the empty list for $m=r=0$. When $m<r$ the endpoints do not fit.

Applying the limit for one and two pairs gives

$$
\lim_{n\to\infty} n^4\operatorname{Cov}(\mathbf1_A,\mathbf1_B)
=(m)_2-m^2=-m.
$$

Lean checks the uniform ordering multiplicity, the four-vertex counts in ordered form, the general limit and eventual negativity for $m>0$. Discovered using GPT-6.2 Astra.

## Reference

1. M. Leander and S. Linusson. [Correlation of paths between distinct vertices in a randomly oriented graph](https://doi.org/10.7146/math.scand.a-21163). *Mathematica Scandinavica* **116** (2015), 287–300, Conjecture 2, p. 295.
