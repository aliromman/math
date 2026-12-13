# Appendix. The weighted interval lemma for Erdős Problem 708

Call a positive integer $y$-smooth if all its prime factors are at most $y$. This includes $1$. We call the primes in $S$ active. Write $[L]=\lbrace 1,\ldots,L\rbrace$ and

$$
\rho_S(t)=2^{-\sum_{p\in S}v_p(t)},\qquad W_S(I)=\sum_{t\in I}\rho_S(t).
$$

Let $N_y(L)$ be the integers in $[L]$ with a prime factor greater than $y$.

**Lemma.** If $y$ is a nonnegative integer, $S$ is a set of primes at most $y$, and $I$ is an interval of $L\ge1$ positive integers, then

$$
\sum_{t\in N_y(L)}\rho_S(t)\le W_S(I).
\tag{5}
$$

Translating $[L]$ can introduce an extra multiple of each prime power. We show that the weight of the smooth integers omitted on the left pays for the resulting loss.

## 1. Adding a prime

Let $R(L)$ be the weight of the $y$-smooth integers in $[L]$, and $\Delta(I)=W_S(I)-W_S([L])$. We prove by induction on $y$ that

$$
-R(L)\le\Delta(I)\le R(L)-\gamma(y,L),
\tag{A}
$$

where $\gamma$ is $2$ if $y\ge3$ and $L\ge8$, is $3/2$ otherwise if $y,L\ge2$, and is $1$ in all remaining cases. Take $[0]$ to be empty. The lower bound is (5). We need the upper bound because introducing a prime subtracts a weighted count on a shorter interval.

For $y\le2$, the only possible active prime is $2$. The identity

$$
2^{-v_2(t)}=1-\sum_{j\ge1}2^{-j}\mathbf1_{2^j\mid t}
$$

gives $-1\le\Delta(I)\le0$, since each count of multiples differs from the initial count by zero or one. The smooth weight includes $1$, and at least $1/2$ from $2$ when $y,L\ge2$. This proves (A).

Increase the cutoff from $p-1$ to $p\ge3$. If $p$ is absent from the new set, the weights stay fixed and $R$ can only increase. When $\gamma$ increases, $p=3$ and $L\ge8$, so the new smooth integer $3$ adds one. Now suppose $p$ is an active prime. Use $\rho,R,\Delta$ for the old quantities and primes for the new ones. For an interval $J$ put $J/p=\lbrace t:pt\in J\rbrace$. Define

$$
f(t)=\rho(t)-\tfrac12\rho'(t),\qquad
E(J,r)=\sum_{t\in J} f(t)-\sum_{t\in[r]} f(t).
$$

At $pt$ the decrease in weight is exactly $f(t)$. Separating the smooth multiples of $p$ gives, for $K=\lfloor L/p\rfloor$,

$$
\Delta'(I)=\Delta(I)-E(I/p,K),\qquad R'(L)=R(L)+\tfrac12R'(K).
\tag{B}
$$

Since $2f(t)$ equals $\rho(t)$ plus $f(t/p)$ when $p\mid t$ and just $\rho(t)$ otherwise,

$$
2E(J,r)=\sum_{t\in J}\rho(t)-\sum_{t\in[r]}\rho(t)
+E(J/p,\lfloor r/p\rfloor).
\tag{C}
$$

If $|J|$ is $r$ or $r+1$, the new length is again the floor quotient or one more. For these two lengths we claim

$$
-\tfrac12R'(r)\le E(J,r)\le\tfrac12R'(r)+e(r).
$$

Take $e(0)=1$. For $r>0$ take $e(r)=0$ if $r\ge p$ or if $p-1\ge3$ and $r\ge8$, and $e(r)=1/2$ otherwise. At $r=0$ use $0\le f\le1$. For $r>0$ apply (A) to the first $r$ terms of $J$, allowing at most one for its extra term. Induction on $r$ in (C) and the identity for $R'$ in (B) give the lower bound and leave an upper error of at most

$$
\frac{1-\gamma(p-1,r)+e(\lfloor r/p\rfloor)}2.
$$

This is at most $1/2$. It is nonpositive when $\gamma=2$, or when $r\ge p$ since then $\gamma\ge3/2$ and the next error is at most $1/2$.

The lower bound on $E$ proves the upper half of (A) by (B), except for the increase of $\gamma$ at $p=3$, $L\ge8$. Here $\Delta(I)\le0$, $R(L)\ge1+1/2+1/4+1/8$, and $K\ge2$. In (C) the first difference for $J=I/3$ is at least $-1$ while $R(K)\ge3/2$. Thus $E(I/3,K)\ge-R'(K)/2+1/4$, which gives the required gap of two.

For the lower half of (A), $L<p$ is immediate since all of $[L]$ is smooth. When $e(K)=0$, (B) suffices. Apart from $K=1,2$, this leaves only $3\le K\le7$ with $K<p$. In that range

$$
\sum_{t\in J}\rho(t)+1\le2\sum_{t\in[K]}\rho(t)\qquad (|J|=K+1).
\tag{D}
$$

Here is the finite calculation. Replacing $t$ by $\gcd(t,420)$ can only increase its weight and is exact on $[7]$. For each subset $T$ of $\lbrace 2,3,5,7\rbrace$ form the periodic list $b_t=2^{5-\sum_{q\in T}v_q(\gcd(t,420))}$. For $K=3,\ldots,7$ and $a=0,\ldots,419$, direct summation gives

$$
32+\sum_{i=1}^{K+1}b_{a+i}\le2\sum_{i=1}^K b_i.
$$

Taking $T$ to be the active primes among these four proves (D). A shorter interval satisfies the same bound by extension. Now $|J/p|\le1$ for $|J|\le K+1$ and $[K]/p$ is empty. Equations (C) and (D) give $2E(J,K)\le\sum_{t\in[K]}\rho(t)=R'(K)$. This completes the induction subject to (5) for $p\le L<3p$.

## 2. The last cofactor

Return to (5), with $y$ prime and $L/3<y\le L$. Each nonsmooth integer up to $L$ is a prime $q>y$ or twice such a prime. Write $\pi(t)$ for the number of primes at most $t$. Set

$$
A_y=\pi(L)-\pi(y),\quad B_y=(\pi(L/2)-\pi(y))_+,\quad V=A_y+\rho_S(2)B_y.
$$

We must prove $W_S(I)\ge V$. A single point can be divisible by arbitrarily high powers. To limit its effect, we stop counting each odd prime after a fixed number of levels.

Write $b(t)=\rho_{S\cap\lbrace 2\rbrace}(t)$ and take $c=2/3$ if $2\in S$, $c=1$ otherwise. For each integer $k\ge0$,

$$
(k+1)b(t)\le 2^k\rho_S(t)+
b(t)\sum_{p\in S,\ p>2}\sum_{j=1}^{k+1}\mathbf1_{p^j\mid t}.
\tag{E}
$$

Indeed, if the total exponent $u$ from the odd primes in $S$ is at most $k$, this says $1+k-u\le2^{k-u}$. Otherwise the truncated counts already sum to at least $k+1$.

Put $F(n)=\sum_{t=1}^n2^{-v_2(t)}$. Splitting off the odd terms gives

$$
F(n)=\lceil n/2\rceil+\tfrac12 F(\lfloor n/2\rfloor),
\qquad 2n/3\le F(n)\le2(n+1)/3
$$

by induction. The binary identity in §1 bounds the binary weight of any $L$ consecutive positive integers between $F(L-1)$ and $F(L)$. For the lower bound count at most $1+\lfloor(L-1)/2^j\rfloor$ multiples at each level. In fact an interval ending at $2^a\ge L$ has weight $F(L-1)+2^{-a}$ by reflection. Division by an odd prime power $p^j$ preserves $b$ on its multiples and gives at most $\lceil L/p^j\rceil$ consecutive quotients.

### Short intervals

For $2\le L<9216$ the following calculation uses only integers. Start with $\ell_0(n)=2n$ and $u_0(n)=\min(3n,2n+2)$. For either function apply

$$
f_{i+1}(n)=3\cdot2^{i+1}\lceil n/2\rceil+f_i(\lfloor n/2\rfloor).
$$

Then $\ell_3(n)\le24F(n)\le u_3(n)$. Multiply (E) by $24$ when $2\in S$ and by $16$ otherwise. In either case the scaled sum of $b$ is at least $\ell_3(L-1)$, and a level with at most $n$ quotients costs at most $u_3(n)$. Since $B_y\le A_y$, the scaled $V$ is at most $12(2A_y+B_y)$. Thus it suffices to check

$$
12\cdot2^k(2A_y+B_y)+
\sum_{2<p\le y}\sum_{j=1}^{k+1}u_3(\lceil L/p^j\rceil)
\le(k+1)\ell_3(L-1).
\tag{F}
$$

Here and below $p$ in a sum runs over primes. For $k=2$ the left side decreases whenever the cutoff passes an odd prime $p>L/3$. The two higher levels cost $48$ together. The first costs at most $60$ if $p\le L/2$ and $36$ otherwise, whereas the first term drops by $144$ or $96$, respectively.

The finite check is now one inequality per length, with one exception. Sieve the primes through $9215$. For each $L=2,\ldots,9215$ except $7$, take $k=2$ and $y=\max(2,\lfloor L/3\rfloor)$. Sum the three terms for each odd prime up to $y$, using $\lceil L/d\rceil=1+\lfloor(L-1)/d\rfloor$. The minimum of the right side of (F) minus the left side is zero. For $L=7$ use $k=1$ at each actual cutoff $y=3,5,7$, giving differences $24,12,12$ respectively.

## 3. Two estimates from factorials

For the remaining lengths put $m=\lfloor L/3\rfloor$, $z=\log m$, $D=\pi(y)-\pi(m)$ and $V_0=A_m+B_m/2$. All logarithms are natural unless a base is indicated. We have

$$
V+D\le V_0\quad(2\in S),\qquad V+D\le 4V_0/3\quad(2\notin S),
$$

since $A_y+D=A_m$ and $B_y\le B_m\le A_m$. We will use the bound

$$
zV_0\le \tfrac{173}{200}L+\tfrac{29}{2}(1+\log L).
\tag{G}
$$

To prove it take the following two lists in corresponding order.

$$
d=(1,2,3,4,5,6,9,10,12,15,18,20,30,36,60,180),
$$

$$
a=(2,-1,-5,-1,-2,4,1,1,-1,2,-2,1,-1,1,-2,-2).
$$

The sum $\sum_i a_i/d_i$ vanishes. Hence $K(t)=\sum_i a_i\lfloor t/d_i\rfloor$ has period $180$ and equals $K(\lfloor t\rfloor)$. Substitution at $t=0,\ldots,179$ gives $K(t)\ge0$, with $K(1)=2$ and $K(2)=3$. Counting prime powers in factorials yields

$$
2zV_0\le\sum_{p^j\le L,\ j\ge1}K(L/p^j)\log p
=\sum_i a_i\log(\lfloor L/d_i\rfloor!).
$$

Indeed the primes above $m$ have floor quotient one or two. By integral comparison, for $1\le t\le L$ the error in replacing $\log(\lfloor t\rfloor!)$ by $t\log t-t$ is at most $1+\log L$. Now $\sum_i|a_i|=29$ and $-\sum_i(a_i/d_i)\log d_i\le1.73$, proving (G).

We also use $\theta(n)=\sum_{p\le n}\log p\le n\log4$. Every prime in $(r+1,2r+1]$ divides $\binom{2r+1}{r}\le2^{2r}$. Induction at $2r+1$ gives the bound from that at $r+1$, and an even integer above two adds no prime.

### Intermediate lengths

Suppose $9216\le L<9{,}000{,}000$. Write $Q=\sum_{2<p\le m}v_p(L!)$. Summing (E), the left side is at least $c(k+1)(L-2)$. Each level for an odd prime $p\le m$ costs at most $c(\lfloor L/p^j\rfloor+2)$ by the binary estimate. For $p>m$ the first level costs at most three and each further level at most one. Consequently

$$
c\big[(k+1)(L-2)-Q-2(k+1)\pi(m)\big]
\le 2^k W_S(I)+(k+4)D.
$$

Since $V+D\le(3c/2)V_0$ and $k+4\le2^k$ for $k=3,4$, it suffices to show

$$
\tfrac32\thinspace 2^k V_0+Q+2(k+1)(\pi(m)+1)\le(k+1)L.
\tag{H}
$$

The same factorial controls both $Q$ and the large primes. Put $d=12\log2$ and $\delta_p=\max(384-\lfloor\log_2(p^{32})\rfloor,0)/384$. Then $d\le\log p+d\delta_p$. The two finite sums

$$
\sum_p\delta_p\le81,\qquad
\sum_{p>2}\frac{\delta_p}{p-1}\le1.31
$$

can be checked by enumerating primes below $4096$ and taking the binary length of $p^{32}$ minus one for the floor. Summing the inequality for $d$ over primes up to $m$ gives $\pi(m)\le m/6+81$ by the bound on $\theta$. Multiplying it by $v_p(L!)$ for the odd primes up to $m$ and using $v_p(L!)\le L/(p-1)$ gives

$$
dQ+\tfrac23zV_0
\le (1.31d-\log2)L+L\log L-L+1+2\log L+\log2.
$$

Indeed, primes above $m$ contribute at least $zA_m\ge2zV_0/3$ to $\log(L!)$. The contribution at $2$ is at least $L\log2-\log L-\log2$ by the binary digit formula for $v_2(L!)$. Use $\log(L!)\le L\log L-L+1+\log L$ for the total. As $\log L\le\min(17,z+1.11)$ and $8.317<d<8.318$, this implies

$$
Q+0.08zV_0\le(1.241+0.121z)L.
$$

The table gives a lower endpoint $N$ for each range and a bound $zV_0\le UL$ from (G).

| Range of $L$ | $N$ | Range of $z$ | $U$ | $k$ |
| --- | ---: | --- | ---: | ---: |
| $9216\le L<49152$ | 9216 | $[8,9.71]$ | 0.885 | 3 |
| $49152\le L<786432$ | 49152 | $[9.70,12.48]$ | 0.870 | 3 |
| $786432\le L<9{,}000{,}000$ | 786432 | $[12.47,15.26]$ | 0.866 | 4 |

Substitution into (H) reduces it to

$$
z\big[(k+1)(8/9-164/N)-1.241-0.121z\big]
-\big(\tfrac32\thinspace 2^k-0.08z\big)U\ge0.
$$

The quadratic is concave and substitution gives a positive value at both endpoints of each indicated $z$ interval. This proves (H).

## 4. Long intervals

Let $L\ge9{,}000{,}000$. We first establish the reciprocal estimate

$$
H(n)=\sum_{p\le n}\frac1{p-1}\le\log\log n+1.15
\qquad(n\ge3{,}000{,}000).
\tag{I}
$$

Write $T(n)=\sum_{p\le n}(\log p)/(p-1)$. For $n\ge65536$ and $k=\lfloor\sqrt n\rfloor$ we have

$$
nT(n)\le\log(n!)+\theta(n)+k\log n+n(\log n)/k.
$$

For $p\le k$, the digit formula in base $p$ gives $n/(p-1)-v_p(n!)\le1+\log n/\log p$. For $p>k$, retaining just the first floor in $v_p(n!)$ bounds the difference by $1+n/(p(p-1))$. Sum after multiplication by $\log p$ and use $\sum_{j>k}1/(j(j-1))=1/k$. The preceding factorial and $\theta$ bounds, with $\log n\le2\log(k+1)\le k/20$ for $k\ge256$, give $T(n)\le\log n+1/2$.

At $b=65536$, direct summation gives $H(b)-T(b)/\log b\le2.506$. An integer check sums

$$
1+\left\lfloor
\frac{10^8(1024-\lfloor\log_2(p^{64})\rfloor)}{1024(p-1)}
\right\rfloor
$$

over primes $p\le b$. The total is $249400505<250600000$. Each summand bounds the corresponding term scaled by $10^8$ from above. As $\log b\ge11$ and $\log\log b\ge2.402$, we get

$$
H(n)\le\log\log n+\frac{T(n)-1/2}{\log n}+0.15
$$

at $n=b$. This propagates from $n$ to $n+1$. First increase $u$ from $\log n$ to $\log(n+1)$ in $\log u+(T(n)-1/2)/u$. Its derivative is nonnegative by the bound on $T(n)$. If $n+1$ is prime, the increments from $T$ and $H$ then agree exactly. This proves (I).

To apply (I), remove from $I$ one point of maximum $p$-valuation for each prime $p\le y$, choosing all these points in the original interval. The remaining set $J$ has at most $\lfloor L/p^j\rfloor$ multiples at every level $p^j$ for those primes. Each possible extra multiple has been removed. We also have $\pi(m)\le0.045L$. Indeed, up to $r=\lfloor m/40\rfloor$ the residue classes modulo six give at most $r/3+3$ primes, and above $r$ each prime contributes at least $16\log2$ to $\theta(m)$, allowing at most $m/8$ more.

Put $\alpha=0.955$, and let $e=0$ if $2\in S$ and $e=1$ otherwise. Set $u=(\log z+1.15-e)/\alpha$. Then

$$
|J|\ge\alpha L-D,\qquad
\sum_{t\in J}\sum_{p\in S}v_p(t)\le\alpha Lu+3D.
$$

For the second inequality, sum the level bounds for primes up to $m$ using (I), subtracting the term for $2$ when absent. Each prime above $m$ contributes at most three by the same floor bounds.

Apply the tangent line to $2^{-v}$ at $u$ and sum over $J$. This gives

$$
W_S(I)\ge2^{-u}\big[\alpha L-(1+(u+3)\log2)D\big]\ge\alpha L\thinspace 2^{-u}-D.
$$

Indeed $\log z\ge2.70$ gives $u\ge5/2$, where $2^{-u}(1+(u+3)\log2)\le1$ and the expression decreases. On the other hand (G) gives $z(V+D)\le0.866(1+e/3)L$. To compare the two estimates, observe that

$$
\alpha z\thinspace 2^{-u}=\alpha\exp\left((1-\tfrac{\log2}{\alpha})\log z
-\tfrac{1.15\log2}{\alpha}\right)2^{e/\alpha}.
$$

The exponent inside the exponential is at least $-0.095$ by $\log2<0.6932$. Thus the first two factors give at least $\alpha(1-0.0475)^2>0.866$, and $2^{e/\alpha}\ge1+e/3$. It follows that $W_S(I)\ge V$. This proves the last case needed for (A), and hence the weighted interval lemma.
