# Proof of Erdős Problem 708

**Abstract.** Let $A$ consist of $n$ distinct positive integers, the largest of which is $M$. From any $M$ consecutive integers one can select at most $2n$ whose product is divisible by the product of the elements of $A$. The constant $2$ is best possible in the limit. The main difficulty is that several inputs may need the same multiple. We use a matching to separate some of these demands, then show that a weighted count of prime powers pays for rounding the remaining fractional selection.

Palomar registered the proof as [PALOMAR-2026-12-24-000090](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000090&version=1). [Terence Tao’s Erdős problems database](https://github.com/teorth/erdosproblems/pull/778) records the Lean proof and lists the problem as `open (Lean)`.

## The interval product problem

The product of any $M$ consecutive integers is divisible by $M!$. How few of them do we need if we ask only for divisibility by a prescribed product of distinct factors from $1$ to $M$?

Gallai posed this question in 1948, according to Erdős and Surányi [1]. Their first example shows why choosing one multiple per input can fail. Take

$$
A=\lbrace 7\cdot11,\ 7\cdot13,\ 11\cdot13\rbrace,\qquad I=[5935,6077]\cap\mathbb Z.
$$

The only member of $I$ divisible by two of these primes is $6006=6\cdot7\cdot11\cdot13$. No member is divisible by $13^2$, so two choices must be multiples of $13$. Without $6006$ we need separate choices for $7$ and $11$. With $6006$ we still need one more factor of each, again in two different places. Four choices suffice, for instance $5950,5951,5954,6006$.

Write $P(S)=\prod_{s\in S}s$. A set $B\subseteq I$ **covers** $A$ if $P(A)\mid P(B)$. For $n\ge1$ define

$$
g(n)=\max_{A,I}\ \min_{B\subseteq I,\ P(A)\mid P(B)} |B|,
$$

where $A$ ranges over $n$-element sets of integers at least $2$ and $I$ over intervals of $\max A$ consecutive integers. The theorem below ensures that the maximum exists. Thus $g(n)$ is the largest of the minimum cover sizes. Requiring exactly $g(n)$ choices in every instance would be impossible for large $n$. The input $\lbrace 2,\ldots,n+1\rbrace$ gives only $n+1$ places, whereas other inputs require nearly $2n$.

Erdős [2, pp. 34–35] asked whether $g(n)<(2+\varepsilon)n$ for each $\varepsilon>0$ and all sufficiently large $n$, and whether even $g(n)\le 2n$. These are the two questions in Problem 708 [3].

**Theorem.** Let $A$ be a nonempty finite set of positive integers, $n=|A|$ and $M=\max A$. For every $x\in\mathbb Z$ there is a set $B$ such that

$$
B\subseteq\lbrace x+1,\ldots,x+M\rbrace,\qquad |B|\le 2n,\qquad P(A)\mid P(B).
$$

The upper bound allows $1$ as an input. It gives the strict inequality of 1992 even for $n=1$, since $2n<(2+\varepsilon)n$ for every $n\ge1$ and $\varepsilon>0$. For the function defined above we have

$$
2n-4(\lfloor\sqrt n\rfloor+1)\le g(n)\le 2n,
\qquad \lim_{n\to\infty}\frac{g(n)}n=2.
$$

Chen [4] proved the $2n$ bound for $M\ge8n^3$ and formalized a general $12n$ bound. Wang [5] obtained $10n$ in general and $2n$ for $M\ge16n^2$. Wang [5] and Bergström [6] each obtained the asymptotic upper coefficient $56501/6400$. Related work treats telescoping estimates [7], small sets [8, 9] and further ranges of $M$ [10].

We use the linear programming approach of Chen, Wang and Bergström. The decisive estimate is a comparison of two intervals with a remainder term. That remainder accounts for the cost of making all choices integral.

## Why the constant is two

We first give the lower bound. The construction of Erdős and Surányi [1, §9] puts almost all the opportunities to collect two different prime factors at a single point.

Choose a finite nonempty set $S$ of primes in $[a,9a/8]$, with $a\ge8$ an integer. We can prescribe $|S|$ as large as we please. Indeed, Chebyshev’s lower bound for $\pi(t^4)$ grows faster than $t^2$. Discard the primes below $8t^2$ and group the rest up to $t^4$ by $\lfloor p/t^2\rfloor$. Some group contains arbitrarily many primes as $t$ grows, and its left endpoint $a$ satisfies $t^2\le a/8$.

Let $A$ be any nonempty set of products of two primes from $S$, allowing squares. Put $R=a^2-2a$. The Chinese remainder theorem gives an integer $c>R$ such that

$$
c\equiv p+p^2\pmod{p^3}\qquad(p\in S).
$$

Take the $M$ integers immediately after $c-R$. Since $M\le81a^2/64\le2R$, every member $b$ satisfies $|b-c|\le R$. If two distinct primes $p,q$ of $S$ divide $b$, then $pq\mid b-c$ and $pq>R$, so $b=c$. If $p^2\mid b$, then $p^2\mid b+p-c$ and $R+p<p^2$, so $b=c-p$. At this point the exponent of $p$ is exactly two.

Write $v_p(b)$ for the exponent of $p$ in $b$. Each choice contributes at most one factor from $S$, apart from at most $|S|-1$ extra factors at $c$ and one extra at each $c-p$. Thus every cover satisfies

$$
2|A|\le\sum_{b\in B}\sum_{p\in S}v_p(b)\le |B|+2|S|-1.
$$

All unordered products of $\ell$ primes, including the squares, give $\ell(\ell+1)/2$ inputs and require at least $\ell(\ell-1)+1$ choices. For arbitrary $n$, split $2m$ primes into two groups of size $m=\lfloor\sqrt n\rfloor+1$. Unique factorization gives $m^2$ distinct products across the groups. Take any $n$ of them. Even the weaker estimate $2n\le |B|+4m$ gives the stated lower bound. In particular, for each $\varepsilon>0$ and **every** sufficiently large $n$, some instance requires more than $(2-\varepsilon)n$ choices.

## Separating the prime demands

For the upper bound we may assume $I=\lbrace x+1,\ldots,x+M\rbrace$ is positive. If $0\in I$, take $\lbrace 0\rbrace$. If $I$ is negative, reflect it and then reflect the selection back. For each $d\ge1$ we have

$$
|\lbrace b\in I:d\mid b\rbrace|\ge\lfloor M/d\rfloor\ge|\lbrace a\in A:d\mid a\rbrace|.
\tag{1}
$$

Our aim is to satisfy the prime demands $\sum_{a\in A}v_p(a)$ simultaneously. Rounding a fractional solution can cost one extra selection per prime, and a single input can have many prime divisors. We first arrange that each prime left for rounding has its own input.

Join the inputs to their prime divisors in a bipartite graph with vertex classes $A$ and $P$. Choose $C\subseteq A$ and $P_0\subseteq P$ with no edge between them and with $|C|+|P_0|$ maximal. Write $R=A\setminus C$ and $H=P\setminus P_0$. Any $S\subseteq R$ has at least $|S|$ neighbors in $P_0$, since otherwise we could add $S$ to $C$ and remove its neighbors from $P_0$. Interchanging the sides gives the same condition for $H$ into $C$. By Hall’s theorem, we can assign to each $a\in R$ a distinct prime $s_a\in P_0$ dividing $a$. A second matching assigns to each $p\in H$ a distinct input $o(p)\in C$ divisible by $p$.

For each $a\in R$ choose a distinct multiple in $I$ of $d_a=a/s_a^{v_{s_a}(a)}$. Indeed, in any nonempty group of these inputs let $d$ be the least cofactor. The removed prime powers are distinct integers at most $M/d$, and the input with cofactor $d$ alone has at least $\lfloor M/d\rfloor$ choices. This proves Hall’s condition again.

These choices cover all powers of each $p\in P_0$ except possibly those removed from the one input matched to $p$. More precisely, at every level $p^j$ the count of selected multiples falls short of the input count by at most one. Whenever it falls short, (1) supplies an unused multiple. One unused integer of largest $p$-valuation therefore fills all deficits for $p$ at once. Make these repairs successively. The resulting set $U$ uses at most $|R|$ repairs and meets every demand outside $H$.

## The cost of rounding

For $p\in H$ let $D_p=\sum_{a\in A}v_p(a)-\sum_{b\in U}v_p(b)$. Put $J=I\setminus U$ and $\eta=1/(4(|H|+1))$. Minimize $\sum_{b\in J}x_b$ subject to

$$
0\le x_b\le1,\qquad
\sum_{b\in J}v_p(b)x_b\ge D_p-1+\eta\quad(p\in H).
$$

Taking every $x_b=1$ works by summing (1) over prime powers. At an optimal vertex at most $|H|$ variables are fractional. Otherwise their columns are dependent and a small perturbation in either direction preserves all prime sums, contrary to extremality. Round these variables up. Each sum is now an integer greater than $D_p-1$, as required.

Write $h(z)=\max(z-1,0)$ and denote the positive part of $u$ by $u_+$. For prices $w_p\ge0$ set $W(t)=\sum_{p\in H}w_pv_p(t)$. Linear programming duality gives the fractional minimum as the maximum of

$$
\sum_{p\in H}w_p(D_p-1+\eta)-\sum_{b\in J}h(W(b)).
$$

Indeed, after pricing the demands, minimizing $(1-W(b))x_b$ on $[0,1]$ gives $-h(W(b))$. We can restrict each price to $[0,1]$. When $w_p>1$, reducing it to one reduces the penalty at every multiple of $p$ by the full change in its score. The total valuation on $J$ meets the relaxed demand.

Add $|U|+|H|$ for the fixed choices and rounding. Since $1-z+h(z)=(1-z)_+$ and $\eta\sum w_p\le1/4$, it suffices to prove

$$
\sum_{a\in A}W(a)-\sum_{b\in I}h(W(b))
+\sum_{b\in U}(1-W(b))_+
+\sum_{p\in H}(1-w_p)\le 2n+\tfrac12.
\tag{2}
$$

Indeed, this gives at most $2n+3/4$ choices, hence at most $2n$.

## A comparison with a remainder

Cap the contribution of each prime at one. Put

$$
Z(t)=\sum_{p\in H}\min(1,w_pv_p(t)),\qquad
s(z)=(2-z)_+,\qquad d(z)=\min(1,h(z)).
$$

The estimate we need is

$$
\sum_{t=1}^M (Z(t)-2)_+
+\tfrac12\sum_{b\in I}d(Z(b))
\le\sum_{b\in I}h(Z(b)).
\tag{3}
$$

To see why the second term matters, first replace $W$ by $Z$ in the first two sums of (2). Their difference can only increase. Indeed, $W-Z=h(W)-h(Z)$ pointwise, since any truncation leaves $Z\ge1$. Each discarded excess $\max(w_pv_p-1,0)$ is a nonnegative linear combination of indicators of divisibility by $p^j$, so (1) applies. As $A\subseteq[1,M]$, (3) and $z=2-s(z)+\max(z-2,0)$ now bound that difference by

$$
2n-\sum_{a\in A}s(Z(a))-\tfrac12\sum_{b\in I}d(Z(b)).
\tag{4}
$$

To bound the last two sums in (2), form the pairs $(a,s_a)$ for $a\in R$ and $(o(p),p)$ for $p\in H$. Both the inputs and the primes in these pairs are distinct.

For $a\in R$, its chosen multiple of $d_a$ carries every priced factor of $a$, and one repair costs at most one. Since $s_a$ is unpriced, the combined contribution is at most

$$
1+(1-Z(a))_+=s(Z(a))+d(Z(a/s_a)).
$$

For $a=o(p)$ we have $Z(a/p)\ge Z(a)-w_p$, whence

$$
1-w_p\le s(Z(a))+d(Z(a/p)).
$$

Indeed, for $Z(a)\le 1+w_p$ the first term suffices, and above that threshold the second term supplies the difference, up to its cap of one.

It remains to count the terms $d(Z(a/p))$. Each pair has at least $p$ multiples of $a/p$ in $I$ by (1), and at each such $b$ we have $d(Z(b))\ge d(Z(a/p))$. Make two copies of each pair and adjoin one extra position, available to everyone, of value one. A group of copies with largest prime $p$ has at least $p+1$ available positions. Label the copies for $2$ by $0,1$ and those for an odd prime $q$ by $q-1,q$. The labels are distinct integers from $0$ to $p$, so the group has at most $p+1$ members. Hall’s theorem gives

$$
2\sum_{(a,p)}d(Z(a/p))\le1+\sum_{b\in I}d(Z(b)).
$$

This is precisely the amount allowed by (4) and the extra half in (2).

## Why a fair coin gives the remainder

For each $p\in H$ split its contribution into levels with values

$$
c_{pj}=\min(1,jw_p)-\min(1,(j-1)w_p),\qquad 1\le j\le v_p(t).
$$

Keep each level independently with probability $1/2$. Let $Y$ be the sum kept and put $F(t)=2\mathbb E h(Y)$. We prove (3) by placing $\sum_{b\in I}F(b)$ between its two sides after moving the remainder to the right.

**The upper estimate.** With $Z=Z(t)$ we have $F(t)\le h(Z)-d(Z)/2$. This is immediate for $Z\le1$. For $1\le Z\le2$, replace any two values $a,b$ strictly between zero and one by $\max(a+b-1,0)$ and $\min(1,a+b)$. Given the other coins, only the two outcomes that keep one of the pair change. Convexity of $h$ shows that their sum cannot decrease. Repetition leaves values $1,Z-1$ and zeros, giving $F\le(Z-1)/2$. If $Z>2$, first scale all values by $2/Z$. Restoring them increases $F$ by at most $Z-2$, since $h$ is $1$-Lipschitz and $2\mathbb E Y=Z$.

**The lower estimate.** We use the following [weighted interval lemma](Argument.md), proved in the appendix. If $S$ is a set of primes at most $y$, put $\rho_S(m)=2^{-\sum_{r\in S}v_r(m)}$. Let $N_y(L)$ consist of the positive integers up to $L$ with a prime factor greater than $y$. For every interval $K$ of $L$ positive integers,

$$
\sum_{m\in N_y(L)}\rho_S(m)
\le \sum_{m\in K}\rho_S(m).
\tag{5}
$$

The restriction on the left is crucial. We show that losing the terms it excludes costs at most the difference between thresholds one and two.

Order the levels by prime, then by exponent. Write $\Delta_a f(u)=f(u+a)-f(u)$. The averaging operator for a level of value $a$ is $T_a=1+\Delta_a/2$. For a list of values $a_1,\ldots,a_m$, successive partial products give

$$
\prod_{\ell=1}^m T_{a_\ell}
=1+\tfrac12\sum_{\ell=1}^m\Delta_{a_\ell}\prod_{s<\ell}T_{a_s}.
$$

Apply this identity to $h$ at zero and multiply by two. The constant term vanishes. For each increment at $(p,i)$ apply the identity again to the product over primes below $p$, leaving the earlier levels at $p$ fixed. The term involving only $p$ vanishes because its total value is at most one. Thus $F(t)$ is a sum over pairs $(p,i),(q,j)$ with $q<p$ of nonnegative terms

$$
\tfrac12\mathbb E\thinspace \Delta_{c_{pi}}\Delta_{c_{qj}}h(X).
\tag{6}
$$

Here $X$ uses the coins at primes below $q$, at $q$ below level $j$, and at $p$ below level $i$. Nonnegativity follows from convexity.

Fix a pair and a particular set of retained levels in $X$. For $r\in S=\lbrace r\in H:r<q\rbrace$ let $k_r$ be the largest retained level at $r$, or zero. This outcome can occur precisely on multiples of

$$
D=p^i q^j\prod_{r\in S}r^{k_r}.
$$

At $t=Dm$ its probability is $2^{-(i+j-2+\sum k_r)}\rho_S(m)$. Each extra level at a lower prime has to be discarded. The value of the double difference is fixed. Thus (5), with $y=q-1$ and $L=\lfloor M/D\rfloor$, transfers this contribution whenever $m$ has a prime factor at least $q$. The multiples of $D$ in $I$ give at least $L$ consecutive quotients. If $L=0$ there is nothing to transfer.

At a given source integer $t$, all pairs qualify regardless of the outcome except possibly the highest levels of the two largest primes of $H$ dividing $t$. Indeed, a further prime above $q$ other than $p$, or a higher power of $p$ or $q$, leaves a factor at least $q$ in $m$. Discard the entire exceptional term $E$. Its two values $a,b$ leave **all** other levels in $X$. Averaging over the four outcomes of the two coins gives

$$
F(t)-E=\mathbb E[h(X+a)+h(X+b)]\ge 2\mathbb E X+a+b-2=Z(t)-2.
$$

The remaining terms are nonnegative. If fewer than two primes occur, $Z(t)\le1$. Summing gives

$$
\sum_{t=1}^M\max(Z(t)-2,0)\le\sum_{b\in I}F(b).
$$

The upper estimate proves (3), and hence the theorem.

## Formal verification

Lean checks the pointwise bound for both input domains and all integer shifts, the strict 1992 inequality for nonnegative shifts, the prime-product constructions, and the limit for the least sufficient budget. The proof includes the finite inequalities in the appendix. The final theorems use only propositional extensionality, classical choice and quotient soundness. These bounds determine the leading constant of $g(n)$ but do not give its exact value for general $n$.

The proof was discovered using GPT-6.2 Astra. The lower-bound construction is due to Erdős and Surányi. The formal proofs of finite separation and rounding adapt Chen’s work [4].

## References

1. P. Erdős and J. Surányi. [Megjegyzések egy versenyfeladathoz](https://users.renyi.hu/~p_erdos/1959-07.pdf). *Matematikai Lapok* **10** (1959), 39–48, §§1, 9.
2. P. Erdős. [Some of my forgotten problems in number theory](https://hrj.episciences.org/125/pdf). *Hardy-Ramanujan Journal* **15** (1992), 34–50.
3. T. F. Bloom. [Erdős Problem 708](https://www.erdosproblems.com/708). *Erdős Problems*.
4. H. Chen. [Explicit upper bounds for the Erdős–Surányi function g(n)](https://doi.org/10.5281/zenodo.22660853). Zenodo (2026). [Lean formalization, revision dc150fd](https://github.com/chy4pro/erdos-708-explicit-upper-bounds/tree/dc150fd723184cc4e6f367aac6e7a8c9c7890f34).
5. Z. Wang. [Fractional-to-integer transference and five-prime bounds for interval divisor covers](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/main/papers/main-paper/main.tex). Preprint (2026).
6. C. Bergström. [Whole-cofactor peeling, extreme-point LP rank rounding, and shifted-interval hinge duality for Erdős Problem 708](https://doi.org/10.5281/zenodo.24342718). Zenodo (2026).
7. C. Bergström. [Scaled-interval hinge telescoping, difference-of-convex obstructions, and smooth proper-divisor matching for Erdős Problem 708](https://doi.org/10.5281/zenodo.24366998). Zenodo (2026).
8. J. Tripodo. [Sharp finite cases of the Erdős–Surányi interval-product problem: g(4) = 5 and g(5) = 6](https://hexagonmath.org/pdf/2611.00694v1). Hexagon Math, 2611.00694v1 (2026).
9. Astra, neon and Q. Hu. [Exact determination of g(7) = 9 for Erdős Problem #708](https://aixiv.science/abs/aixiv.261126.000004). aiXiv 261126.000004 (2026).
10. Astra, neon and Q. Hu. [Partial progress toward the asymptotic 2n upper bound for Erdős Problem #708](https://aixiv.science/abs/aixiv.261127.000002). aiXiv 261127.000002 (2026).
