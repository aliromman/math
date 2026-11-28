# Two selections per input

Let $A$ be a set of $n$ positive integers at most $M$. Every interval $I$ of $M$ consecutive positive integers contains a set $B$ such that

$$
|B|\le 2n,\qquad \prod_{a\in A}a\mid\prod_{b\in B}b.
$$

Taking $M=\max A$ gives the bound asked for by Erdős. An interval that contains zero needs only that one selection. Reflection deals with an interval of negative integers. The lower examples of Erdős and Surányi show that no smaller constant works for all $n$. [Original construction, §9](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [Erdős’s question, pp. 34–35](https://hrj.episciences.org/125/pdf)

Write $v_p(t)$ for the exponent of $p$ in $t$. Every positive interval of length $M$ contains at least $\lfloor M/d\rfloor$ multiples of $d$. We use this fact both to select distinct positions and to compare the values of two intervals.

## A matching fixes some of the positions

Let $P$ be the primes in the inputs. Join each $a\in A$ to its prime divisors. Choose an edge-free pair $C\subseteq A$, $P_0\subseteq P$ maximizing $|C|+|P_0|$. Put $R=A\setminus C$ and $H=P\setminus P_0$.

Every $S\subseteq R$ has at least $|S|$ neighbors in $P_0$. Otherwise we could add $S$ to $C$, remove its neighbors from $P_0$, and increase the sum. The same argument gives at least $|T|$ neighbors in $C$ for every $T\subseteq H$. Hall’s theorem therefore gives a distinct prime $s_a\in P_0$ dividing each $a\in R$, and a distinct owner $o(p)\in C$ divisible by each $p\in H$.

For $a\in R$, write $d_a=a/s_a^{v_{s_a}(a)}$. Choose a distinct multiple $b_a\in I$ of each $d_a$. To check Hall’s condition, take a nonempty subset of rows and let $d$ be its smallest cofactor. The corresponding powers of the distinct $s_a$ are distinct integers at most $M/d$. The row with cofactor $d$ alone has at least $\lfloor M/d\rfloor$ choices.

These anchors almost cover $P_0$. For fixed $p\in P_0$, every row carrying $p$ has a distinct anchor with at least its full $p$-valuation, except possibly the unique row with $s_a=p$. At each threshold $p^j$, the deficit is at most one. If there is a deficit, some unused multiple of $p^j$ exists by the interval count. One unused site of greatest $p$-valuation fills all such deficits at once. Let $U$ be the anchors together with these repairs. There are at most $|R|$ repairs. The positions in $U$ meet the entire demand at every $p\in P_0$. [Matching and repairs](Pointwise/Matching.lean)

## The interval estimate

Give the remaining primes prices $0\le w_p\le1$. Define the genuine and capped scores

$$
W(t)=\sum_{p\in H}w_p v_p(t),\qquad Z(t)=\sum_{p\in H}\min(1,w_pv_p(t)).
$$

Write $h(z)=(z-1)_+$ and $d(z)=\min(1,h(z))$. The estimate we need is

$$
\sum_{t=1}^M (Z(t)-2)_+ + \frac12\sum_{b\in I}d(Z(b))
\ \le\ \sum_{b\in I}h(Z(b)). \tag{1}
$$

Give level $j$ at prime $p$ the price $c_{pj}=\min(1,jw_p)-\min(1,(j-1)w_p)$. At $t$, independently retain each level $1\le j\le v_p(t)$ with probability $1/2$. Write $Y$ for the retained price and $F(t)=2\mathbb E h(Y)$. The full price of any one base is at most one.

To compare intervals, expand $F$ by adding bases in increasing order. Each single-base term vanishes. Expanding each base increment by its successive levels gives nonnegative terms indexed by $q<p$, $i\le v_p(t)$ and $j\le v_q(t)$. With $\Delta_u f(x)=f(x+u)-f(x)$, the term is

$$
\tfrac12\mathbb E\,\Delta_{c_{pi}}\Delta_{c_{qj}}h(X).
$$

Here $X$ includes all levels at bases below $q$, the first $i-1$ levels at $p$, and the first $j-1$ at $q$. This formula follows by telescoping the commuting averages $f(x)\mapsto(f(x)+f(x+c))/2$ twice. Convexity gives the indicated sign.

Fix one choice of the retained lower levels. At each lower base $r$ let $k_r$ be its largest retained level, with zero for an empty set. A contribution requires divisibility by $D=p^i q^j\prod_{r<q}r^{k_r}$. On writing $t=Dm$, its coefficient is a fixed nonnegative constant times $2^{-\sum_{r<q}v_r(m)}$, where the sum uses the lower bases in $H$. The choices internal to levels $i$ and $j$ have fixed probabilities. The sieve lemma transfers this coefficient from the initial multiples whose quotient has a prime factor at least $q$ to multiples in $I$. There are at least $\lfloor M/D\rfloor$ consecutive target quotients. [Sieve lemma and proof](PointwiseSieve.md)

At a source integer, the only pair that can lose mass uses the two largest present bases and their highest levels. Any larger base, or any higher copy of either base, leaves a prime factor at least $q$ in the quotient. For this exceptional pair let $a,b$ be its two level prices and let $X$ include all the other levels. If its full contribution is $D_0$, averaging the four outcomes of the two omitted bits gives

$$
F-D_0=Z-2+\mathbb E\big[(1-X-a)_++(1-X-b)_+\big].
$$

All other terms are nonnegative. Thus the transferred source mass is at least $(Z-2)_+$. If fewer than two bases are present, this hinge vanishes.

On the target side, $F\le h(Z)-d(Z)/2$. For $Z\le1$ this is immediate. For $1\le Z\le2$, spread two coefficients $0<a\le b<1$ farther apart, keeping their sum and stopping when one reaches zero or one. Condition on all other bits. Convexity of $h$ shows that this can only increase $\mathbb E h(Y)$. Continuing leaves the nonzero weights $1,Z-1$, for which $\mathbb E h(Y)=(Z-1)/4$. For $Z>2$, multiply every coefficient by $2/Z$. The increase in $F$ on restoring the original weights is at most $Z-2$, since $h$ is 1-Lipschitz and $2\mathbb E Y=Z$. This proves the target inequality and hence (1). [Fair averages](Pointwise/FairMean.lean) · [Interval estimate](Pointwise/Envelope.lean)

## Paying for integer selections

Write $g(z)=(1-z)_+$, $s(z)=(2-z)_+$ and

$$
L(w)=\sum_{a\in A}W(a)-\sum_{b\in I}h(W(b)).
$$

Capping the individual prime scores can only increase $L$. Indeed, the excess above one for each prime transfers separately by the counts at its powers. On each site the sum of these excesses is exactly $W-Z=h(W)-h(Z)$. Since $z=2-s(z)+(z-2)_+$, inequality (1) gives

$$
L(w)\le 2n-\sum_{a\in A}s(Z(a))-\tfrac12\sum_{b\in I} d(Z(b)).
$$

The fixed sites add a cost $\sum_{b\in U}g(W(b))$. Each repair costs at most one, and each anchor has all the priced factors of its input. The fixed cost is therefore at most $\sum_{a\in R}(1+g(Z(a)))$. We also need $1-w_p$ for every $p\in H$. Each of these costs has a distinct witness row and prime. For a row $a\in R$, its prime $s_a$ is unpriced, so

$$
1+g(Z(a))=s(Z(a))+d(Z(a/s_a)).
$$

For $p\in H$ take its owner $a=o(p)$. Removing a single $p$ lowers the capped score by at most $w_p$. Checking the three linear pieces of $d$ gives

$$
1-w_p\le s(Z(a))+d(Z(a/p)).
$$

For each witness $(a,p)$, all multiples of $a/p$ in $I$ have bonus at least $d(Z(a/p))$. There are at least $p$ of them. Make two copies of each witness and allow one extra common position of bonus one. Hall’s condition holds. Associate the two labels $0,1$ to prime 2 and $p-1,p$ to each odd prime. For any group of copies with largest prime $p$, its distinct labels lie in $[0,p]$, and its union of choices contains at least $p+1$ positions. It follows that twice the sum of the witness bonuses is at most $1+\sum_I d(Z)$. Combining the estimates gives

$$
L(w)+\sum_{b\in U}g(W(b))+\sum_{p\in H}(1-w_p)\le 2n+\tfrac12. \tag{2}
$$

It remains to select extra positions in $J=I\setminus U$. Let $D_p=\sum_A v_p-\sum_U v_p$ and $\eta=1/[4(|H|+1)]$. Use the fractional selection problem on $J$ with demands $D_p-1+\eta$, costs one, and site variables in $[0,1]$. Taking the whole interval is feasible. The dual objective at prices $w$ is

$$
\sum_{p\in H}w_p(D_p-1+\eta)-\sum_{b\in J}h(W(b)).
$$

It suffices to consider prices at most one. Above that value each site with a positive valuation at the prime already has score at least one, and the total site valuation is at least the demand. There is an optimal fractional solution with at most $|H|$ fractional coordinates. One can preserve its row sums and move in a cost-nonincreasing direction until a coordinate reaches an endpoint whenever there are more. Rounding up therefore adds at most $|H|$ selections. [Finite duality and rounding](Selection.lean)

Add $|U|+|H|$ to the dual objective. The result is the left side of (2) plus $\eta\sum_p w_p$. Thus the total number selected is less than $2n+1$. It is an integer, so it is at most $2n$. Each rounded valuation sum is also an integer. Meeting $D_p-1+\eta$ forces it to meet $D_p$. All primes of the source product are now covered. [Payment](Pointwise/Payment.lean) · [Integral conclusion](Pointwise/Rounding.lean) · [Final theorem](Proof.lean)
