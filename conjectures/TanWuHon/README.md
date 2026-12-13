# Solution to Tan, Wu and Hon’s Problem 1 on the periodicity threshold for partitions avoiding a prescribed sum

**Abstract.** A partition of a positive integer into positive parts avoids $f$ if no submultiset of its parts has sum $f$. Write $\rho(f,n)$ for the largest number of parts in such a partition of $n$. If $L$ is the least positive integer not dividing $f$, then increasing the total $f+r$ by $L$ increases the optimum by one whenever $r\ge f$ and $r>2(f-1)L$. We prove that this threshold has the right order and determine the last failure exactly for odd $f\ge3$.

## The periodicity problem

Tan, Wu and Hon [1, Corollary 3.1] express the minimum number of comparisons in their tiny-pan coin-weighing problem as $f+r-\rho(f,f+r)$. They proved eventual periodicity of the increment beyond $L((L+1)(f-1)+\lceil f/L\rceil)$ and proposed the smaller threshold below in [1, §5, Problem 1].

**Theorem.** Let $1\le f\le r$ be integers and let $L$ be as above. Then

$$
\rho(f,f+r+L)=\rho(f,f+r)+1\qquad\text{if }r>2(f-1)L.
$$

For every $f\ge1152$ a step fails at some $r\ge fL/2$. For odd $f$, the exact answer is $(f+r)/2$ if $r$ is odd, and $\max(f,r/2)$ if $r$ is even. The first of these two formulas is due to Tan, Wu and Hon.

## Forcing copies of the least nondivisor

Call a partition stable if it contains at least $c=\max(1,\lfloor f/L\rfloor)$ copies of $L$. Adding an $L$ to a stable avoiding partition preserves avoidance. A forbidden selection using the new part would leave an old copy unused, so the same sum was already possible. Conversely we may delete an $L$ from a stable optimum at the larger total. Thus stability of both optima suffices.

A partition of $f+r$ with $\lceil r/L\rceil-1$ copies of $L$ and one remaining part greater than $f$ avoids $f$. Hence the size $k$ of any optimum satisfies

$$
r\le Lk,\qquad f+r\le Lk+f,\qquad k\ge2f-1
$$

above the proposed threshold. We first bound multiplicities of parts smaller than $L$.

**Lemma.** If all parts are at most $M$ and at least $M$ parts equal a divisor $s$ of $f$, an avoiding partition has fewer than $f$ parts.

Reserve $M$ copies of $s$. Among any $s$ remaining parts two of the $s+1$ partial sums agree modulo $s$. Remove the intervening block of weight $js$, $1\le j\le M$. The reserve realizes every multiple of $s$ through $Ms$. Adding the block extends this coverage to the new total, since the two progressions overlap. Repeat until fewer than $s$ parts remain. The weight used is at most $f-s$ by avoidance, proving the lemma.

If a part $s<L$ occurred $2L-1$ times, apply the lemma to all parts below $2L$. At most $f-1$ parts could be that small, forcing weight at least $(f-1)+2L(k-f+1)>Lk+f$. Thus each $s<L$ occurs at most $2L-2$ times.

With $m$ copies of $L$, comparison with the baseline $L+1$ gives

$$
Lk+f\ge(L+1)k-m-D,\qquad
D=(2L-2)\sum_{s=1}^{L-1}(L+1-s)=(L-1)^2(L+2).
$$

Therefore $m\ge f-1-D$. This proves stability if $L\le f$ and $D+\lfloor f/L\rfloor<f$.

## Finite exceptions

For $L\ge13$ we have $f\ge4L^3$. Indeed $\operatorname{lcm}(1,\ldots,L-1)$ divides $f$. For $L$ in $[13,16]$, $[17,50]$, $[51,1000]$, the least common multiples through $12,16,30$ respectively already give the bound at the upper endpoints. Above $1000$ the largest powers of $2,3,5,7$ below $L$ have product at least $L^4/210$ dividing $f$. Since $D<2L^3$, these cases are settled.

For each $2\le L\le12$ take positive multiples $f$ of the indicated least common multiple through $2D+L$, excluding multiples of $L$ and pairs already settled. This range suffices since $\lfloor f/L\rfloor\le f/2$. There are 36 pairs, the largest $f$ being $420$.

Here is a reproducible finite check. Put $h=2f-1$, except for $f=1,2,4,6$, where $h=2,6,9,15$ respectively. If $k\ge h$, the $h$ smallest parts have total at most $Lh+f$ by averaging. If stability fails, this sample contains at most $c-1$ copies of $L$ and at most $2L-2$ copies of each smaller part.

Branch on multiplicities of $s=1,\ldots,L+2$ in increasing order. Start with attainable sums $A=\lbrace0\rbrace$, $h$ slots and budget $Lh+f$. At a state with $b$ slots and budget $W$, cap each remaining multiplicity $C_j$ at $b$ and the limits above. Further reduce $C_j$ to at most $i-1$ whenever $i\ge1$ and $f-ij\in A$. Discard a state if for any $s\le t\le2L+2$,

$$
W+\sum_{j=s}^{t-1}(t-j)C_j<tb.
$$

Indeed the sum bounds the possible savings below weight $t$ per slot. For each $0\le i\le C_s$ with $is\le W$, subtract $i$ slots and $is$ weight and replace $A$ by $\bigcup_{j=0}^i(A+js)$. Apply the discard test also at $s=L+3$. No branch survives in any of the 36 cases, excluding every unstable sample.

Only the following short ranges $r\le L(h-1)$ remain above the threshold. The final column gives the optima for the first $L$ values of $r$. Each successive block increases them by one, including the extra block needed to test the last step.

| $f$ | $L$ | $r$ | First block |
| ---: | ---: | --- | --- |
| 1 | 2 | 1–2 | 1, 1 |
| 2 | 3 | 7–15 | 3, 4, 4 |
| 4 | 3 | 19–24 | 8, 8, 8 |
| 6 | 4 | 41–56 | 12, 13, 13, 12 |

To compute the table, start at total zero with attainable set $\lbrace0\rbrace$ and length zero. Append each possible positive part $j$ within the target total, replace $A$ by $A\cup(A+j)$, and discard states containing $f$. Sums above $f$ may be dropped because all parts are positive. Retain the greatest length at each total and attainable set. Future extensions depend only on this pair. This completes the upper threshold proof.

## A failure on the same scale

Suppose $f\ge8L^2$. Set $m=2f-1$ and take an optimum at $f+mL$. By stability reserve $\lfloor f/L\rfloor$ copies of $L$. Remove blocks of weight divisible by $L$ from the rest by the partial-sum argument until fewer than $L$ parts remain. Their weight is congruent to $f$ modulo $L$ and exceeds $f$, since otherwise the reserve could complete it to $f$.

The other parts therefore weigh less than $mL$. Their total deficit below $L$ is at most $D\le2L^3$, so the full optimum is less than $m+L+2L^2$. Put $t=f-L-2L^2$. Then $tL\ge f$ and $f-1$ ones together with $tL+1$ give at least $f$ parts at $f+tL$. If every step from there to $f+mL$ succeeded, the latter optimum would be at least $f+m-t=m+L+2L^2$, a contradiction.

Thus a step fails for $(f-L-2L^2)L\le r\le2(f-1)L$. For $f\ge1152$, either $L\le12$ or the least-common-multiple bound applies. Both give $f\ge8L^2$ and hence $r\ge fL/2$.

## Exact values for odd forbidden weight

Let $f$ be odd, so $L=2$. If an avoiding partition with $k>f$ parts contains a one, start there and keep adding unused parts of size at most $S+1$, where $S$ is the current sum. Subset sums cover every integer through $S$, so at termination $1\le S<f$. At most $S$ parts have been used, and each remaining part is at least $S+2$. Thus the total $n$ satisfies

$$
n-2k\ge S(k-S-1)\ge S(f-S)\ge f-1.
$$

If $n=f+r$ is even this gives $k\le n/2$, also immediate without a one or when $k\le f$. All twos attain equality.

If $n$ is odd and $k>f$, we claim $n\ge2k+f$. With a one, parity gives the claim. Otherwise proceed by induction on odd $f$, the case $f=1$ following from parity. If $n<2k+f<3k$, there must be a two and some part $b>2$. Replace $2,b$ by $b-2$. A selection of weight $f-2$ would lift to one of weight $f$, either by restoring $b$ or by adding the discarded two. Induction gives $n-4\ge2(k-1)+f-2$, a contradiction.

Hence for even $r$ the optimum is at most $\max(f,r/2)$. Both lower bounds follow from $f-1$ ones and $r+1$, or $r/2-1$ twos and $f+2$. Comparing consecutive values at distance two gives the exact last failure $r=2f-2$ for every odd $f\ge3$.

Lean verifies the general threshold including the finite exclusions and initial optima, both lower bounds on failed steps and the odd formulas. Discovered using GPT-6.2 Astra.

## Reference

1. T.-S. Tan, D.-Y. Wu and W.-K. Hon. [Partitions of n that avoid partitions of f, and an application to the tiny-pan coin weighing problem](https://doi.org/10.1016/j.disc.2016.09.034). *Discrete Mathematics* **340** (2017), 1397–1404, §5, Problem 1.
