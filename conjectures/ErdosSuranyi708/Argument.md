# Proof that $g(n)\le 2n$

Let $A$ be a set of $n\ge 1$ positive integers and let $M=\max A$. Every run of $M$ consecutive integers contains a set $B$ with

$$
|B|\le 2n,\qquad \prod_{a\in A}a\mid\prod_{b\in B}b.
$$

Erdős asked whether $g(n)<(2+\varepsilon)n$ for all large $n$, and whether perhaps $g(n)\le 2n$. The bound above is the second statement, for every $n$. It implies the first: $2n<(2+\varepsilon)n$ as soon as $n\ge 1$. The 1959 construction, formalized in `HistoricalLower.lean`, shows that for every $\varepsilon>0$ and all large $n$ some input forces more than $(2-\varepsilon)n$ selections. With $g(n)$ the least budget that always suffices, `Limit.lean` concludes $g(n)=(2+o(1))n$. [1959 paper, §9](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [1992 questions, pp. 34–35](https://hrj.episciences.org/125/pdf)

Here $g(n)$ is the worst-case minimum number of selections. The inequality is $|B|\le g(n)$, not a requirement that every covering set have size exactly $g(n)$. The inputs $2,\ldots,n+1$ sit in an interval of length $n+1$, so a reading that demanded $|B|=g(n)$ together with the 1959 lower bound would be impossible. The 1992 formulation takes the inputs to be at least 2 and the window to start at a nonnegative integer. The argument also allows the input 1, as in the 1959 problem, and an arbitrary integer starting point. A window that contains 0 is covered by $\{0\}$, since every integer divides 0. A wholly negative window reflects to a positive one.

Write $v_p(t)$ for the exponent of $p$ in $t$. Every interval of $M$ positive integers contains at least $\lfloor M/d\rfloor$ multiples of $d$.

## A matching fixes some of the positions

Let $P$ be the primes dividing the inputs, and let $I$ be the target interval. Join each $a\in A$ to its prime divisors. Choose an edge-free pair $C\subseteq A$, $P_0\subseteq P$ maximizing $|C|+|P_0|$. Put $R=A\setminus C$ and $H=P\setminus P_0$.

Every $S\subseteq R$ has at least $|S|$ neighbors in $P_0$. Otherwise one could add $S$ to $C$, remove its neighbors from $P_0$, and increase the sum. The same argument gives at least $|T|$ neighbors in $C$ for every $T\subseteq H$. Hall’s theorem therefore assigns a distinct prime $s_a\in P_0$ to each $a\in R$, and a distinct owner $o(p)\in C$ to each $p\in H$.

For $a\in R$, write $d_a=a/s_a^{v_{s_a}(a)}$. Choose a distinct multiple $b_a\in I$ of each $d_a$. To check Hall’s condition, take a nonempty subset of these rows and let $d$ be its smallest cofactor. The corresponding powers of the distinct primes $s_a$ are distinct integers at most $M/d$, and the row with cofactor $d$ alone has at least $\lfloor M/d\rfloor$ choices.

These anchors meet the demand at every prime in $P_0$, except possibly the unique row whose matched prime is $p$. At each threshold $p^j$ the deficit is at most one, and the interval count supplies an unused multiple of $p^j$ when a deficit remains. One unused site of greatest $p$-valuation fills every such deficit. Let $U$ be the anchors together with these repairs. There are at most $|R|$ repairs, and the positions in $U$ meet the entire demand at every $p\in P_0$. [Matching and repairs](Pointwise/Matching.lean)

## The interval estimate

Give the remaining primes prices $0\le w_p\le 1$. Define the genuine and capped scores

$$
W(t)=\sum_{p\in H}w_p v_p(t),\qquad Z(t)=\sum_{p\in H}\min(1,w_pv_p(t)).
$$

Write $h(z)=(z-1)_+$ and $d(z)=\min(1,h(z))$. The estimate used below is

$$
\sum_{t=1}^M (Z(t)-2)_+ + \frac12\sum_{b\in I}d(Z(b))
\ \le\ \sum_{b\in I}h(Z(b)). \tag{1}
$$

Give level $j$ at prime $p$ the price $c_{pj}=\min(1,jw_p)-\min(1,(j-1)w_p)$. At an integer $t$, retain each level $1\le j\le v_p(t)$ independently with probability $1/2$. Write $Y$ for the retained price and $F(t)=2\mathbb E h(Y)$. The full price of any one prime is at most one.

Expand $F$ by adding primes in increasing order. Each single-prime term vanishes. Expanding each increment by its successive levels gives nonnegative terms indexed by $q<p$, a level $i$ at $p$, and a level $j$ at $q$. With $\Delta_u f(x)=f(x+u)-f(x)$, the term is

$$
\tfrac12\mathbb E\,\Delta_{c_{pi}}\Delta_{c_{qj}}h(X).
$$

Here $X$ includes every level at primes below $q$, the first $i-1$ levels at $p$, and the first $j-1$ at $q$. The formula is the double telescoping of the averaging map $f(x)\mapsto(f(x)+f(x+c))/2$. Convexity gives the sign.

Fix the retained lower levels. At each lower prime $r$ let $k_r$ be its largest retained level, or zero if none is retained. A contribution requires divisibility by $D=p^i q^j\prod_{r<q}r^{k_r}$. On writing $t=Dm$, the coefficient is a fixed nonnegative constant times $2^{-\sum_{r<q}v_r(m)}$, summed over the lower primes in $H$. The sieve moves this weight from the initial multiples whose quotient has a prime factor at least $q$ to every interval of the same length. There are at least $\lfloor M/D\rfloor$ consecutive target quotients. [Sieve](PointwiseSieve.md)

At a source integer, the only pair that can lose mass uses the two largest present primes and their highest levels. Any larger prime, or any higher copy of either prime, leaves a prime factor at least $q$ in the quotient. For this exceptional pair let $a,b$ be its two level prices and let $X$ include the other levels. If $D_0$ is its full contribution, averaging the four outcomes of the two omitted bits gives

$$
F-D_0=Z-2+\mathbb E\big[(1-X-a)_++(1-X-b)_+\big].
$$

Every other term is nonnegative, so the transferred source mass is at least $(Z-2)_+$. The hinge vanishes when fewer than two primes are present.

On the target, $F\le h(Z)-d(Z)/2$. For $Z\le 1$ this is immediate. For $1\le Z\le 2$, spread two coefficients $0<a\le b<1$ farther apart, keeping their sum, and stop when one reaches zero or one. Conditioning on the other bits and using convexity of $h$, this does not decrease $\mathbb E h(Y)$. The nonzero weights that remain are $1$ and $Z-1$, for which $\mathbb E h(Y)=(Z-1)/4$. For $Z>2$, multiply every coefficient by $2/Z$. Restoring the original weights increases $F$ by at most $Z-2$, because $h$ is 1-Lipschitz and $2\mathbb E Y=Z$. This is the target half of (1). [Fair averages](Pointwise/FairMean.lean) · [Interval estimate](Pointwise/Envelope.lean)

## Where the sieve is a finite check

The inductive step of the sieve loses mass only in the last-cofactor range $L/3<y\le L$, where $y$ is the cutoff prime and $L$ is the length. In that range the initial integers with a prime factor above $y$ are the primes $q\in(y,L]$ and the products $2q$. Their weight is a difference of prime counts.

- For $L<2000$, every eligible prime cutoff is decided directly.
- For $2000\le L<9{,}000{,}000$, the same integer tests are checked on a finite grid. Lengths grow by about one percent, and each block is split into three cutoff rectangles. Above 1201 the certificate counts every integer coprime to the product of the primes through 1201, which includes every larger prime, and it charges $1+\lfloor 2^{30}/(q-1)\rfloor$ for each odd candidate. The kernel checks the cumulative counts and the rectangle inequalities. The grid contains 197,614 endpoints and 2,529 ranges.
- For $L\ge 9{,}000{,}000$, a Chebyshev kernel of modulus 180 bounds the weighted prime sum by $(173/200)L+(29/2)(1+\log L)$, which is at most $0.866L$. A supporting line for the geometric weights, using $\sum_{p\le m}1/(p-1)\le\log\log m+1.15$, exceeds that bound once $\log\log(L/3)\ge 2.70$.

The constant 0.866 is an artifact of this kernel. The prime-count comparison itself is already below the support line at much smaller lengths, but no uniform multiple of $L$ with coefficient at least $3/4$ can close the estimate before the support line rises through $3/4$. Replacing the kernel would move the threshold. It would not remove the finite range. [Small lengths](Pointwise/SmallEndpoint.lean) · [Grid](Pointwise/MediumSamples.lean) · [Large lengths](Pointwise/LargeEndpoint.lean)

## Paying for integer selections

Write $g(z)=(1-z)_+$, $s(z)=(2-z)_+$ and

$$
L(w)=\sum_{a\in A}W(a)-\sum_{b\in I}h(W(b)).
$$

Capping the individual prime scores can only increase $L$. The excess above one at each prime transfers by the counts at its powers, and on each site the excesses sum to $W-Z=h(W)-h(Z)$. Since $z=2-s(z)+(z-2)_+$, inequality (1) gives

$$
L(w)\le 2n-\sum_{a\in A}s(Z(a))-\tfrac12\sum_{b\in I} d(Z(b)).
$$

The fixed sites add a cost $\sum_{b\in U}g(W(b))$. Each repair costs at most one, and each anchor carries all the priced factors of its input, so the fixed cost is at most $\sum_{a\in R}(1+g(Z(a)))$. The estimate also needs $1-w_p$ for every $p\in H$. For a row $a\in R$, its matched prime is unpriced, and

$$
1+g(Z(a))=s(Z(a))+d(Z(a/s_a)).
$$

For $p\in H$, take its owner $a=o(p)$. Removing one factor $p$ lowers the capped score by at most $w_p$, and the three linear pieces of $d$ give $1-w_p\le s(Z(a))+d(Z(a/p))$.

Each witness $(a,p)$ has at least $p$ multiples of $a/p$ in $I$, and each of those sites has bonus at least $d(Z(a/p))$. Make two copies of each witness and allow one extra common position of bonus one. For any group of copies whose largest prime is $p$, the distinct labels lie in $\{0,\ldots,p\}$ and their available positions number at least $p+1$. Twice the sum of the witness bonuses is therefore at most $1+\sum_I d(Z)$. Combining these estimates gives

$$
L(w)+\sum_{b\in U}g(W(b))+\sum_{p\in H}(1-w_p)\le 2n+\tfrac12. \tag{2}
$$

Select the remaining positions in $J=I\setminus U$. Let $D_p=\sum_A v_p-\sum_U v_p$ and $\eta=1/[4(|H|+1)]$. Solve the fractional selection problem on $J$ with demands $D_p-1+\eta$, unit costs, and variables in $[0,1]$. The whole interval is feasible. The dual objective at prices $w$ is

$$
\sum_{p\in H}w_p(D_p-1+\eta)-\sum_{b\in J}h(W(b)).
$$

Prices above one can be cut to one: a site with positive valuation at such a prime already has score at least one, and the total site valuation meets the demand. An optimal fractional solution has at most $|H|$ fractional coordinates. Rounding them up adds at most $|H|$ selections. [Finite duality](Selection.lean)

Adding $|U|+|H|$ to the dual objective produces the left side of (2) plus the positive term $\eta\sum_p w_p$. The number of selected positions is therefore less than $2n+1$. It is an integer, so it is at most $2n$. Each rounded valuation sum is an integer, and meeting $D_p-1+\eta$ forces it to meet $D_p$. Every prime in the source product is covered. [Payment](Pointwise/Payment.lean) · [Integral conclusion](Pointwise/Rounding.lean)

## How the Lean proof is arranged

`Pointwise/Matching.lean` builds the anchors and the repairs. `Pointwise/Payment.lean` turns them into the budget $2n+1/2$. `Pointwise/Envelope.lean`, with `FairMean.lean` and `ValuationPairs.lean`, proves the interval comparison (1). `Pointwise/Sieve.lean` moves each weighted count from $\{1,\ldots,L\}$ to every interval of length $L$; the finite range is `MediumSamples.lean` and the large range is `LargeEndpoint.lean`. `Pointwise/Rounding.lean` rounds the fractional solution. `Proof.lean` records the exact bound and derives the 1992 form from it.
