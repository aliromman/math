# Proof of Lazarev, Miller and O’Bryant’s Conjecture 8.2 on the start of the longest sumset interval

**Abstract.** Condition a random sumset on missing exactly $k$ sums. The expected start of its longest interval converges, as the underlying interval grows, to a value within an absolute constant of $k/2$. All choices among tied longest intervals have the same limit. The proof separates the shift caused by empty margins from the distance to the last hole near the left end.

## Which interval?

Choose $A$ uniformly among subsets of $\lbrace0,\ldots,n-1\rbrace$. Let $K$ count the holes in $[0,2n-2]$, that is, integers outside $A+A$ with repetitions allowed. A rule $W$ selects the left endpoint of any longest interval of consecutive integers contained in $A+A$. For the empty sumset allow a run of length zero anywhere in the sum window, including its right boundary.

**Theorem.** There is one function $e$ such that for every selection rule and every fixed $k\ge0$,

$$
\lim_{n\to\infty}\mathbb E[W\mid K=k]=e(k),\qquad
\sup_{k\ge0}|e(k)-k/2|<\infty.
$$

The conditioning event has positive probability for all sufficiently large $n$. This gives slope $1/2$ in Conjecture 8.2 of Lazarev, Miller and O'Bryant in the accepted manuscript and version 3. The [earlier formulation](https://arxiv.org/pdf/1109.4700v2#page=32) concerns the position after the last missing sum.

For nonempty $A$, trim $u$ unused sites at the left and $v$ at the right, leaving a word of length $N=n-u-v$ with occupied endpoints. Write $a=u+v$. If its sumset has $j$ holes in $[0,2N-2]$, then $K=2a+j$. Each run shifts by $2u$ when the margins are restored. Thus we need both the hole count of the trimmed word and the position of its central run.

## A finite estimate for the last missing sum

Take independent fair bits on $[0,t)$, $t\ge1$, and let $B$ be the occupied sites. A hole is an integer in $[0,t)$ outside $B+B$. We claim that

$$
\Pr(0\in B,\ m\text{ holes},\ t-1\text{ a hole})
\le C\thinspace 2^{-m/2-t/256}. \tag{1}
$$

The factor $2^{-m/2}$ alone would just balance the cost of an empty margin. The extra decay in $t$ makes a first moment summable.

**Restricting the available sites.** First drop $0\in B$. Fix a large integer $q$, put $h=\lfloor t/q^3\rfloor+1$ and $w=q^2h$. We cover all possible $B$ by sets of size at most

$$
t-m/2+w+t/(2q).
$$

For $m<w$ the full interval suffices. Otherwise at least $w$ holes lie at or above $m-w$. Split $[0,t)$ into at most $q$ bands of length at most $w$. Some band ending just before $s$ contains a set $S$ of at least $qh$ of these holes. In particular $s\ge m-w$.

In $[0,s)$ join $x,y$ if $x+y\in S$, allowing loops. Starting with all sites available, choose an occupied site whenever it has more than $h$ available neighbors and delete those neighbors. Every deleted site is empty. Each step removes more than $h$ sites, so there are at most $q^3$ steps. When the procedure stops, let $U$ consist of available sites with at most $h$ available neighbors. This contains every occupied site below $s$ and is determined by $s,S$ and the chosen sites.

For each $a\in S$, the sets $U$ and $a-U$ lie together in an interval of at most $s+w$ integers, so at least $2|U|-s-w$ ordered pairs from $U$ sum to $a$. Counting all such pairs by first entry gives

$$
(2|U|-s-w)|S|\le sh.
$$

Adjoining $[s,t)$ to $U$ gives the claimed size bound. There are at most $2^w(t+1)^{O(q^3)}$ descriptions, since only the band, its subset of holes and the selected sites are needed.

**Using the final hole.** In any available set of size $c$, reflection about $(t-1)/2$ gives at least $c-(t+1)/2$ disjoint pairs of distinct sites. Each pair admits three choices instead of four. Thus the number of possible $B$ in the set is at most

$$
2^c(3/4)^{c-(t+1)/2}\le 2^{3c/4+(t+1)/8}
$$

when $c\ge(t+1)/2$. For smaller $c$ the last bound follows from $2^c$ alone. Sum over descriptions and divide by $2^t$. Since $w\le t/q+q^2$, choosing $q$ large and absorbing the polynomial factor gives, for any $\epsilon>0$,

$$
C_\epsilon\thinspace 2^{-m/2-(t-m)/8+\epsilon t}.
$$

With $\epsilon=1/256$ this proves (1) when $t-m\ge t/16$. Otherwise restore $0\in B$. Then $B\subseteq B+B$, so $|B|\le t-m$. Weighting subsets by $8^{-|B|}$ gives a probability at most $8^{t-m}(9/16)^t$, which satisfies (1) since $9/16<2^{-3/4}$.

## The two ends of a long interval

For fair bits on the nonnegative integers, let $p(m,t)$ be the joint probability that zero is occupied, there are $m$ holes and the last is $t-1$, with $t=0$ for no holes. For a sum $x$ the disjoint pairs of distinct sites summing to $x$ give a missing probability at most $(3/4)^{x/2}$. Thus only finitely many holes occur almost surely, and (1) applies to $p(m,t)$ by restriction to the first $t$ bits.

In a word of length $N$ split the sum interval at $N$, reading $[0,N)$ from the left and $[N,2N-1)$ from the right. On each side record the hole count and one plus the distance of the furthest hole from that end, using zero for no holes. For fixed records $(m,t),(\ell,s)$ the probability of these records **and occupied endpoints** tends to $p(m,t)p(\ell,s)$. Indeed, fixed initial windows at opposite ends use disjoint bits for large $N$, and the geometric tail just proved bounds the probability of any hole outside them uniformly in $N$.

Consequently the limiting probability of occupied endpoints and $j$ holes is

$$
D_j=\sum_{m+\ell=j}\ \sum_{t,s\ge0}p(m,t)p(\ell,s).
$$

Both $D_0,D_1$ are positive. On one side force a long initial block to be full, or full except at 1. Below its length these give zero holes or just the hole 1. For later holes, forcing sites to be occupied can only reduce their probability, while conditioning site 1 to be empty costs at most a factor of two. The remaining geometric tail can be made less than one.

## Why ties disappear

With $t,s$ as above, the trimmed sumset contains every integer in $[t,2N-1-s)$. If $3(t+s)<2N-1$, this run is bounded by holes or the ends of the window and is longer than both remaining pieces combined. It is the unique longest run. For all $N$ the selected start in trimmed coordinates is at most $3(t+s)$, since when the inequality fails this bound covers the entire window.

The single-side geometric tail gives a uniform bound tending to zero on the contribution of $t+s>M$ to the first moment as $M\to\infty$. Indeed, $t+s>M$ requires one extent to exceed $M/2$ and their sum is at most twice the larger. On the remaining records the longest start is exactly $t$ for large $N$. Thus the limiting *unnormalized* first moment on occupied-endpoint words with $j$ holes is

$$
H_j=\sum_{m+\ell=j}\ \sum_{t,s\ge0}t\thinspace p(m,t)p(\ell,s),
$$

uniformly over any choices in ties, including rules that depend on the removed margins. Estimate (1) and $m\le t$ give $\sum_{m,t}(1+t)2^{m/2}p(m,t)<\infty$. Hence

$$
\sum_{j\ge0}2^{j/2}\bigl((j+1)D_j+H_j\bigr)<\infty.
$$

## Restoring the margins

At fixed $a$ the $a+1$ allocations each cost a factor $2^{-a}$ in probability. The mean shift $2u$ over these allocations is $a$. For fixed $k$, the empty sample eventually drops out and only finitely many $a$ occur. With $w_a=(a+1)2^{-a}$ we obtain

$$
e(k)=\frac{\sum_{2a+j=k}w_a(aD_j+H_j)}{\sum_{2a+j=k}w_aD_j}.
$$

The denominator is the limiting probability of the conditioning event. After division by $(\lfloor k/2\rfloor+1)2^{-k/2}$ it is at least $\min(D_0,D_1)>0$, by the term of matching parity. Each rescaled weight is at most $2^{j/2}$. Subtracting $k/2$ inside the quotient leaves $H_j-jD_j/2$ in place of $aD_j+H_j$. The convergent series above therefore bounds the error uniformly.

**Formal verification.** Lean proves that an admissible rule exists, that one limit works for every rule, and that the error is bounded with limiting slope $1/2$. Discovered using GPT-6.2 Astra.

Green and Morris obtained the critical exponential rate for the one-sided hole count. Mazur proved faster decay with zero occupied. Estimate (1) retains the last-hole position and applies directly to finite windows.

## References

1. O. Lazarev, S. J. Miller and K. O'Bryant, [Distribution of missing sums in sumsets](https://doi.org/10.1080/10586458.2013.743304), *Experimental Mathematics* **22** (2013), 132–156, [§8](https://arxiv.org/pdf/1109.4700v3#page=34).
2. B. Green and R. Morris, [Counting sets with small sumset and applications](https://ora.ox.ac.uk/objects/uuid%3Ab86abc16-fe93-43b0-9c20-9593ab538229), *Combinatorica* **36** (2016), 129–159.
3. P. Mazur, [A structure theorem for sets of small popular doubling](https://doi.org/10.4064/aa171-3-2), *Acta Arithmetica* **171** (2015), Proposition 6.1.
