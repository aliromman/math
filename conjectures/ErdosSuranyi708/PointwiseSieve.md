# The weighted interval sieve

Let $S$ be a set of primes at most $y$, and put
$g(t)=2^{-\sum_{p\in S}v_p(t)}$. Write $[L]=\{1,\ldots,L\}$.
For every interval $I$ of $L\ge1$ positive integers,

$$
\sum_{\substack{t\in[L]\\ \exists\,q>y\text{ prime},\ q\mid t}}g(t)
\;\le\;\sum_{t\in I}g(t).
$$

Thus the interval supplies at least the weight of all initial integers having a prime factor above the cutoff. The factor $2^{-v_p(t)}$ is the probability that independent fair choices omit every occurrence of $p$ in $t$.

## Adding one prime

Write $M(J)=\sum_{t\in J}g(t)$ and $D(I)=M(I)-M([L])$. Let $H(L)$ be the weight of the $y$-smooth integers in $[L]$, including $1$. We prove the stronger bounds

$$-H(L)\le D(I)\le H(L)-u,$$

where $u=1$, increasing to $3/2$ if $y,L\ge2$, and to $2$ if $y\ge3$ and $L\ge8$. The lower bound gives the sieve inequality by removing the smooth initial terms.

When the cutoff reaches a new active prime $p$, mark new quantities with a prime. At a quotient $m$, the weight lost from $pm$ is $c(m)=g(m)-g'(m)/2$, with $0\le c(m)\le1$. Put $C(J)=\sum_{m\in J}c(m)$ and $J/p=\{m:pm\in J\}$. Then

$$
 M'(J)=M(J)-C(J/p),\qquad
 C(J)=\tfrac12\bigl(M(J)+C(J/p)\bigr),\qquad
 H'(L)=H(L)+\tfrac12H'(\lfloor L/p\rfloor).
$$

The last identity separates the smooth inputs divisible by $p$. These three identities include every power of $p$.

For an interval $J$ with $r$ or $r+1$ terms, write $E(r,J)=C(J)-C([r])$ and $k=\lfloor r/p\rfloor$. The interval $J/p$ has $k$ or $k+1$ terms. For $r>0$, let $J_r$ contain the first $r$ terms of $J$. The recurrence gives

$$2E(r,J)=D(J_r)+e+E(k,J/p),\qquad 0\le e=M(J)-M(J_r)\le1.$$

Consequently $-H'(r)/2\le E(r,J)\le H'(r)/2+\eta_r$. One may take $\eta_0=1$ and $\eta_r=\max(0,(1-u+\eta_k)/2)$ for $r>0$, using the old upper gap at length $r$. In particular $\eta_r\le1/2$ for $r>0$. It vanishes if $u=2$, or if $u\ge3/2$ and $k\ge1$.

Set $K=\lfloor L/p\rfloor$. The new discrepancy is $D'(I)=D(I)-E(K,I/p)$. The lower bound on $E$ preserves every old upper gap. The upper bound on $E$ proves the new lower bound whenever $\eta_K=0$. This includes $K\ge p\ge3$ and $K\ge8$ with $K<p$. If $p>L$, all initial inputs are already smooth. An inactive prime preserves the weights and increases the smooth reserve whenever it supplies a new smooth input.

At cutoff $2$ one has $-1\le D\le0$. Indeed, for each $2^j$ the interval has either zero or one more multiple than $[L]$, and its coefficient in the weight loss is $2^{-j}$ when $2$ is active. The inputs $1,2$ contribute at least $3/2$ to $H(L)$. For $L\ge8$, the inputs $1,2,4,8$ contribute at least $15/8$. For these lengths the upper gap gains at least one if $3$ is inactive. If $3$ is active, the recurrence for $E$ gives an additional gap of at least $(H(K)+D(J_K))/2\ge1/4$, since $K\ge2$. This establishes the upper gap of $2$.

## Three to seven quotients

Suppose $3\le K\le7$ and $K<p$. The interval $I/p$ has at most $K+1$ terms and $I/p^2$ has at most one. The recurrence for $C$ shows that the required bound follows from

$$M(J)+1\le2M([K])\qquad(|J|=K+1).$$

Every integer from $1$ to $7$ divides $420=2^2\cdot3\cdot5\cdot7$. Replacing $g(t)$ by $g(\gcd(t,420))$ increases the left side and preserves the right side. For each subset $T\subseteq\{2,3,5,7\}$ form the $420$ integers $w_i=32\cdot 2^{-\sum_{p\in T}v_p(\gcd(i,420))}$. With indices taken modulo $420$, minimize $2\sum_{i=1}^Kw_i-32-\sum_{i=1}^{K+1}w_{a+i}$ over all subsets and all residues $a$. For $K=3,4,5,6,7$ the respective minima are $12,8,30,20,46$.

## One or two quotients

Here $L/3<y=p\le L$. Every initial input with a prime factor above $y$ is a prime $q>y$ or twice such a prime. Put $a=\pi(L)-\pi(y)$ and $b=\max(0,\pi(L/2)-\pi(y))$. Their total weight is $a+b/2$ if $2\in S$ and $a+b$ otherwise.

For every prime $q\le y$, remove one interval site where $v_q$ is greatest. Keep $N=L-\pi(y)$ remaining sites. At each level $j\ge1$ at most $\lfloor L/q^j\rfloor$ of these sites are multiples of $q^j$. Indeed, any nonempty original level contains the removed maximum. In particular the surviving $q$-valuations sum to at most $v_q(L!)$.

For the finite calculation put $Q=\sum_{3\le q\le y,\ q\text{ prime}}v_q(L!)$. If $2$ is inactive, a sufficient condition is $(d+2)N\ge Q+(a+b)2^{d+1}$ for some integer $d\ge0$. It follows by summing $2^{d+1-m}+m\ge d+2$ over the surviving exponents $m$. For active $2$, put $B=\lfloor\log_2L\rfloor$. A sufficient condition is

$$
(d+2)N\ge Q+(a+b/2)2^{d+1}
 +\sum_{j=1}^B \frac{\min(N,\lfloor L/2^j\rfloor)}{2^{\max(0,j-d-1)}}.
$$

To verify it, write each exponent as $u+v$, where $u=v_2(t)$ and $v$ counts the odd active factors. Then

$$2^{d+1-u-v}+v+\sum_{j=1}^{u}2^{-\max(0,j-d-1)}\ge d+2.$$

For $u\le d+1$ this is the preceding integer inequality. For $u>d+1$ the sum is $d+2-2^{d+1-u}$. Equality holds when $v=0$, and $v\ge1$ already exceeds $2^{d+1-u}$. Summing over sites and using the level counts proves the sufficient condition.

Both tests use integer arithmetic after multiplication by $2^{B+1}$. An independent reproduction can compute $\pi$ by the sieve of Eratosthenes and $Q$ by $v_q(L!)=\sum_{j\ge1}\lfloor L/q^j\rfloor$. Test both inequalities with $0\le d\le8$, allowing different witnesses. For $L<2000$ test each eligible prime cutoff. Starting at $s=2000$, group lengths $s\le L\le t=\min(9215,s+\lfloor s/100\rfloor)$, then set $s=t+1$. The ranges $y\le2L/5$, $2L/5<y\le L/2$ and $y>L/2$ fit inside rectangles with cutoff endpoints $(l,h)=(\lfloor s/3\rfloor,\lfloor2t/5\rfloor)$, $(\lfloor2s/5\rfloor,\lfloor t/2\rfloor)$ and $(\lfloor s/2\rfloor,t)$. In each rectangle use $N=s-\pi(h)$, $Q=\sum_{3\le q\le h}v_q(t!)$ over primes, $a=\pi(t)-\pi(l)$ and $L=t$ in the level counts. Use $b=\max(0,\pi(t/2)-\pi(l))$ in the first two ranges and $b=0$ in the third. The disjoint-site proof still applies after discarding extra sites to reach the smaller $N$. There are 152 blocks and 456 cutoff rectangles between 2000 and 9215. The Lean certificates use conservative versions of the same tests. Above 1201 they count all integers coprime to the product of the primes through 1201. These candidates include every prime in the range, so both counts in an interval and positive reciprocal sums give upper bounds. For each odd candidate $q$, charge $1+\lfloor 2^{30}/(q-1)\rfloor$ units. Multiplying the sum by $L/2^{30}$ bounds the total odd valuation because $v_q(L!)\le L/(q-1)$ for prime $q$. The kernel checks the cumulative counts and sums at the sample points and the inequalities in every rectangle. [Small lengths](Pointwise/SmallEndpoint.lean) · [Count bounds and rectangle proof](Pointwise/MediumBounds.lean)

## A uniform bound from 9216

Put $m=\lfloor L/3\rfloor$, $z=\log m$, and let $V$ be the initial rough mass at cutoff $m$ with $2$ active. Let $Q=\sum_{2<p\le m}v_p(L!)$ over odd primes. A sufficient condition for every cutoff $y\ge m$ and every set of active primes is

$$
\tfrac32\,2^k V+Q+2(k+1)(\pi(m)+1)\le (k+1)L,
\qquad k\in\{3,4\}.
$$

To see this, give each site its weight $h(t)=2^{-v_2(t)}$ if $2$ is active, and set $h(t)=1$ otherwise. Write $c=2/3$ in the first case and $c=1$ in the second. The initial sum $A(n)=\sum_{t\le n}2^{-v_2(t)}$ satisfies $A(2n)=n+A(n)/2$ and $A(2n+1)=A(2n)+1$. Thus $0\le A(n)-2n/3\le2/3$. The one-prime discrepancy bound gives $c(L-2)\le\sum_I h(t)\le c(L+1)$ on every interval of length $L$.

For the odd active primes, apply $2^{k-j}+j\ge k+1$ to their total exponent at each site. Each prime's exponent can be capped at $k+1$ in the linear term. If any exponent reaches this cap, that term already pays $k+1$. Multiples of an odd prime power $p^i$ form a quotient interval of length at most $\lfloor L/p^i\rfloor+1$, and $h(p^it)=h(t)$. Their total $h$-weight is at most $c(\lfloor L/p^i\rfloor+2)$. Summing through level $k+1$ charges each odd prime at most $c(v_p(L!)+2(k+1))$. Above $m$, the unweighted charge is at most $k+4\le2^k$, and each such cutoff prime removes at least one from the rough source. At $m$ the inactive-$2$ source is at most $3V/2$. This proves the sufficient condition. [Parity estimate](Pointwise/Parity.lean)

The source and the odd exponent budget use the same factorial. Take $d=\log4096$ and $r_p=\max(0,1-\log p/d)$. The inequality $d\le\log p+d r_p$ gives $\pi(m)\le m/6+81$ by Chebyshev's bound $\theta(m)\le m\log4$. Below $m$, each odd prime contributes $v_p(L!)\log p$ to $\log(L!)$, with $v_p(L!)\le L/(p-1)$. Above $m$, each prime contributes at least $z$, and there are at least $2V/3$ such primes. The calibration uses only primes through 4096. In particular $\sum r_p\le81$ and $\sum_{p>2}r_p/(p-1)\le1.31$. Subtracting the contribution of $2$ and applying the factorial bounds gives the following inequality. [Factorial budget](Pointwise/MiddleBudget.lean)

$$
 Q+0.08zV\le(1.241+0.121z)L
 \quad(9216\le L\le9{,}000{,}000).
$$

The modulus-180 kernel below bounds $zV/L$. On the three ranges cut at $49{,}152$ and $786{,}432$, its upper bounds are $0.885$, $0.870$ and $0.866$. Substituting these in the sufficient condition gives a concave quadratic in $z$ on each range. The two endpoint values suffice in each case, with $k=3,3,4$ respectively. [Uniform comparison](Pointwise/MiddleEndpoint.lean)

## Large lengths

Let $m=\lfloor L/3\rfloor$, $z=\log m$ and $P=\pi(y)-\pi(m)$. Put $e=0$ if 2 is active and $e=1$ otherwise. Write $V$ for the rough source mass $a+(1+e)b/2$. Two prime estimates at the base cutoff $m$ suffice.

First, put $A=\pi(L)-\pi(m)$ and $B=\pi(\lfloor L/2\rfloor)-\pi(m)$. For $L\ge9{,}000{,}000$,

$$
(A+B/2)z\le 0.866 L,\qquad \pi(m)\le 0.045 L.
$$

Here is a certificate for the first estimate. For the ordered divisors $d=1,2,3,4,5,6,9,10,12,15,18,20,30,36,60,180$ use coefficients $c_d=2,-1,-5,-1,-2,4,1,1,-1,2,-2,1,-1,1,-2,-2$. The function $K(t)=\sum_d c_d\lfloor t/d\rfloor$ has period 180 since $\sum c_d/d=0$. Its 180 residues are nonnegative and $K(1)=2$, $K(2)=3$. The identity

$$
\sum_{q\le L}K(\lfloor L/q\rfloor)\Lambda(q)
=\sum_d c_d\log(\lfloor L/d\rfloor!)
$$

follows by counting prime powers in each factorial. Here $\Lambda(p^j)=\log p$ for primes $p$ and $j\ge1$, and $\Lambda(q)=0$ otherwise. On the left, primes between $m$ and $L/2$ have coefficient 3, and those above $L/2$ have coefficient 2. On the right, replacing each factorial logarithm by $(L/d)\log(L/d)-L/d$ incurs an error of at most $29(1+\log L)$ by integral comparison. The main term is at most $1.73L$ because $-\sum (c_d/d)\log d\le1.73$. Dividing by two gives the claimed bound. For the second estimate, count primes up to $\lfloor m/40\rfloor$ by their residues modulo 6 and bound the rest by Chebyshev’s estimate on the sum of their logarithms. [Factorial bounds](Pointwise/Factorial.lean) · [Prime counts and certificate](Pointwise/PrimeCounts.lean)

The initial rough mass decreases by at least one per additional prime as the cutoff moves from $m$ to $y$. If 2 is inactive, $A+B\le(4/3)(A+B/2)$ since $B\le A$. Hence

$$ (V+P)z\le0.866(1+e/3)L. $$

For the remaining interval sites put $N=|T|$ and $Q=\sum_{t\in T}\sum_{p\in S}v_p(t)$. Legendre’s formula gives $v_p(L!)\le L/(p-1)$. For $p>m$ the valuation is at most three. For the small primes one has

$$ \sum_{p\le m}\frac1{p-1}\le\log\log m+1.15. $$

One elementary proof first bounds $F(n)=\sum_{p\le n}\log p/(p-1)$ by $\log n+1/2$ for $n\ge65536$. Compare $nF(n)$ to $\log(n!)$, splitting the rounding error at $\lfloor\sqrt n\rfloor$ and applying Chebyshev’s bound. To remove the factor $\log p$, bound the reciprocal sum by $\log\log n+(F(n)-1/2)/\log n+0.15$. At $n=65536$, the required weighted reciprocal sum is at most $2.506$. The direct calculation stops at 8192. Split $(8192,65536]$ into 56 blocks of length 1024. In each block use the weight at its leftmost integer and count integers coprime to the primes through 31. If $C_P(t)$ counts the integers in $[t]$ divisible by none of the primes in $P$, then $C_{P\cup\{p\}}(t)=C_P(t)-C_P(\lfloor t/p\rfloor)$ for $p\notin P$. This computes the block counts by division. With weights rounded upward in units of $10^{-8}$, the initial part costs $247{,}378{,}909$ units and the 56 blocks cost $3{,}199{,}856$. Their sum is below $250{,}600{,}000$. When $n$ increases by one, a new prime contributes exactly the same increment to the two sides at the new denominator. Between increments the right side increases because $F(n)-1/2\le\log n$. [Reciprocal prime sum](Pointwise/PrimeMoment.lean)

Set $\rho=0.955$ and $u=(\log z+1.15-e)/\rho$. Deleting at most one site per prime gives $N\ge\rho L-P$. The preceding valuation bounds give $Q\le\rho Lu+3P$. The supporting line of $2^{-v}$ at $u$ now yields

$$
\sum_{t\in T}g(t)
\ge 2^{-u}\big[(1+u\log 2)N-(\log 2)Q\big]
\ge \rho L2^{-u}-P.
$$

The last inequality uses $2^{-u}(1+(u+3)\log 2)\le1$ for $u\ge5/2$. Since $\log z\ge2.70$, the definition of $u$ gives $u\ge5/2$ and $\rho z2^{-u}\ge0.866(1+e/3)$. For the latter inequality, $z2^{-u}$ increases with $z$ since $\rho>\log 2$. At $e=0$ and $\log z=2.70$, the exponent $\log z-u\log 2$ exceeds $-0.095$ using $\log 2<0.6932$. Thus $\rho z2^{-u}\ge0.955(1-0.0475)^2>0.866$. Changing $e$ from zero to one multiplies it by $2^{1/\rho}>4/3$. Combining the two bounds gives $\sum_{t\in I}g(t)\ge V$ for every large length. [Supporting-line estimates and conclusion](Pointwise/LargeEndpoint.lean)
