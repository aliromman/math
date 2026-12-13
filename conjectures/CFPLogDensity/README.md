# Proof of Conlon, Fox and Pham’s Conjecture 10 on the logarithmic density of monochromatic subset sums

**Abstract.** In every partition of the positive integers into $r\ge3$ classes, one class has finite subset sums of upper logarithmic density at least $(1-1/(2b))/(1-b^{-r})$, where $b>1$ solves $b^r-2rb+r-1=0$. This proves sharpness of the cyclic coloring of Conlon, Fox and Pham. The key is to count a complete dyadic interval only after the next gap. Under a smaller density bound, these delayed counts would force a bounded product to grow geometrically.

## The extremal constant

For $A\subseteq\mathbb N_{>0}$ write $\Sigma(A)$ for the sums of finite subsets of $A$, each term used at most once. For a set $S$ put

$$
\overline d_{\log}(S)=
\limsup_{x\to\infty}\frac{1}{\log x}
\sum_{n\in S\cap[1,x]}\frac1n.
$$

Let $c_r$ be the infimum, over partitions into $r$ nonempty classes $A_i$, of $\max_i\overline d_{\log}(\Sigma(A_i))$. Conlon, Fox and Pham answered Erdős's two-color question by proving $c_2=(2+\sqrt3)/4$. Their Conjecture 10 predicts sharpness of their upper bound for all larger $r$.

**Theorem.** For every integer $r\ge3$, the polynomial $x^r-2rx+r-1$ has a unique root $b>1$. The infimum is attained and equals

$$
c_r=\frac{1-1/(2b)}{1-b^{-r}}
=\left(1-\frac1{2b}\right)\left(1+\frac1{2rb-r}\right).
$$

The polynomial is negative at 1, decreases to its only minimum on $(1,\infty)$ and then increases to infinity. Write $c$ for the first displayed expression. Since $b^r-1=2rb-r$, the two expressions agree and $2rbc=b^r$, $2rb(1-c)=r-1$. In particular $0<c<1$.

## Why a color fills a long interval

For every sufficiently large $N=2^j$, some color in $[N,2N)$ has subset sums containing every integer in

$$
[D N(j+1), N^2/D]
$$

for a constant $D$ depending only on $r$. Conlon, Fox and Pham's Lemma 2 would suffice for the application below. We give the dyadic argument directly.

Put $Q=(r+1)!$. Inside $[N,2N)$ place disjoint groups

$$
x,\ x+Q,\ \ldots,\ x+rQ
$$

with $x\equiv1\pmod Q$ and successive starting points spaced by $Q^2$. Each group contains a monochromatic pair. By pigeonholing both its positions and its color, we obtain at least $\eta N$ pairs for some $\eta>0$ depending only on $r$. Their common difference $d=Qh$, $1\le h\le r$, divides $Q^2$. The lower endpoints are therefore congruent to one another modulo $d$ and coprime to $d$.

Choosing one member of each of $L$ pairs gives a progression of $L$ steps of size $d$. Take $L$ sufficiently large in terms of $r$ alone. If the progression currently has $w$ steps, a fresh pair differing by $ad$ with $1\le a\le w$ extends it to $w+a$ steps. Indeed, the two translates overlap in the same residue class.

We can reach $4N$ steps with $O_r(j+1)$ pairs. To see this, as long as $L\le w<4N$, divide $[N,2N)$ into intervals of length $w$ with a possible shorter last interval. If at least $\eta N/2$ unused lower endpoints remain, one interval contains at least

$$
\frac{\eta N}{2(1+N/w)}\ge\frac{\eta w}{10}
$$

of them. Its extreme endpoints differ by a multiple of $d$ between $\eta w/20$ and $w$ for $L$ large enough. Using these two endpoints as the next pair increases the step count by a fixed positive fraction. The resulting logarithmic number of choices leaves the required supply for large $N$.

Reserve $d-1$ more lower endpoints. Their successive partial sums, including zero, represent all residues modulo $d$ and span at most $2N(d-1)$. Translating the progression by these sums therefore fills an integer interval of length at least $4Nd-2N(d-1)>2N$ in the common range. Its lower end is $O_r(N(j+1))$. Each remaining lower endpoint is less than $2N$, so adjoining it extends the interval by its value. A positive proportion of $N$ endpoints remain, each at least $N$, giving the required upper end.

## Counting only completed runs

For each color let $F_i$ consist of the nonnegative indices $j$ for which every integer of $[2^j,2^{j+1})$ lies in $\Sigma(A_i)$. Each such interval contributes at least $\log 2$ in reciprocal mass. Suppose that every density is strictly below some $C<c$. Using the slack at the cutoffs $2^n$ gives, for large $n$,

$$
1+|F_i\cap[0,n)|\le Cn.
$$

Fix a large integer $K$, and put $p=K+1$, $q=2K-1$. Taking $N=2^{Kt}$ in the interval estimate gives, for every large integer $t$, a color covering all indices in $[pt,q(t+1))$. Indeed $2^t$ eventually exceeds $D(Kt+1)$ and $2^{t-q}$ eventually exceeds $D$.

Let $A_i^{\ast}(t)$ be one plus the number of $j\in F_i$ below $qt$ for which some $h\notin F_i$ satisfies $j<h<q(t+1)$. Each count is nondecreasing, and

$$
0<P(t)=\frac{\prod_i A_i^{\ast}(t)}{(qt)^r}\le C^r
$$

for large $t$. The delay ensures that a whole run can be charged at once. For the covering color $i$, let $h$ be the first missing index at or above $pt$. It exists by the density bound, and $u=\lfloor h/q\rfloor>t$. Every index in $[pt,qu)$ now counts at $u$, with witness $h$, and none counted at $t$. Hence

$$
A_i^{\ast}(u)-A_i^{\ast}(t)\ge qu-pt.
$$

If $P(u)\le gP(t)$ for $g>1$, monotonicity of the other factors gives $A_i^{\ast}(t)\ge A_i^{\ast}(u)(t/u)^r/g$. Thus with $z=t/u$ and $a=A_i^{\ast}(u)/(qu)\le C$,

$$
(p/q)z\ge1-a+az^r/g\ge1-C+Cz^r/g.
$$

But Bernoulli's inequality $(bz)^r\ge1+r(bz-1)$ and the identities for $c$ give $1-c+cz^r\ge z/2$. Replacing $c$ by $C$ makes this strict for $0\le z<1$, and the gap at 1 is already $1/2$. By compactness we can choose $K$ large and $g>1$ close enough to 1 that $(p/q)z<1-C+Cz^r/g$ throughout $[0,1]$. Consequently every sufficiently large $t$ admits a later $u$ with $P(u)>gP(t)$. Iteration contradicts boundedness.

## Attainment

Use the cyclic coloring of Conlon, Fox and Pham. Give $n$ color $k\bmod r$ if $b^k\le\log n<b^{k+1}$ for $k\ge0$, and give the finitely many smaller integers color zero. Every color occurs since the lengths of these blocks tend to infinity. A subset sum with largest summand $n$ lies between $n$ and $n^2$. Up to a bounded initial part, its logarithm for color $i$ therefore belongs to

$$
\bigcup_{j\ge0}[a_j,2ba_j],\qquad a_j=b^{i+rj},\quad 0\le i<r.
$$

These intervals are disjoint since $b^r-2b=(r-1)(2b-1)>0$. The fraction of $[0,Y]$ covered rises inside each interval and falls in each gap. At $Y=2ba_m$ it is $(1-1/(2b))\sum_{j=0}^m b^{-rj}\le c$. On a logarithmic interval $[u,v]$ the reciprocal mass is at most $v-u+1$ by integral comparison. Only $O_r(1+\log(1+Y))$ intervals meet $[0,Y]$, so the error divided by $Y$ tends to zero. Each density is at most $c$, and the lower bound gives equality for the maximum.

**Formal verification.** Lean proves the dyadic estimate, the density comparison at integer and real cutoffs, the product argument and attainment. OpenAI Codex assisted with the multicolor lower bound and its formalization.

## References

1. D. Conlon, J. Fox and H. T. Pham, [The upper logarithmic density of monochromatic subset sums](https://doi.org/10.1112/mtk.12167), *Mathematika* **68** (2022), 1292–1301, Theorem 1, Lemma 2 and Conjecture 10.
2. P. Erdős, [Some new problems and results in number theory](https://www.renyi.hu/~p_erdos/1982-32.pdf), *Number Theory* (Mysore, 1981), Lecture Notes in Mathematics **938** (1982), 50–74.
3. P. Erdős, [Miscellaneous problems in number theory](https://renyi.hu/~p_erdos/1982-08.pdf), *Congressus Numerantium* **34** (1982), 25–45.
