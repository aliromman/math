# Proof of Somu and Tran’s Conjecture 14 on sums of a practical number and two polygonal numbers

**Abstract.** For $s=4,5,6,7,8,10$, every positive integer is a practical number plus two ordinary $s$-gonal numbers, allowing zero indices. We prove Somu and Tran's Conjecture 14 by constructing small representatives of every residue class as sums of two polygonal numbers. The moduli are chosen so that the remaining multiple is practical.

## The representation problem

A positive integer $p$ is *practical* if each integer from one to $p$ is a sum of distinct positive divisors of $p$. Write $P_s(x)=(s-2)\binom{x}{2}+x$. Somu and Tran [1, Theorem 2] proved eventual representation for each $s>3$. They tested six orders below $10^8$ and gave obstructions for the others.

**Theorem.** For $s\in\lbrace4,5,6,7,8,10\rbrace$ and every integer $n\ge1$, there exist a practical number $p$ and nonnegative integers $x,y$ with

$$
n=p+P_s(x)+P_s(y).
$$

For example $43=6+P_{10}(2)+P_{10}(3)$.

## Practical multiples

Say that $m$ covers $B$ if subset sums of its positive divisors include $[0,B]\cap\mathbb Z$. If $B\ge m$ and $1\le t\le B+1$, then $mt$ is practical. Indeed write the target as $tb+r$ with $0\le r<t$ and $b\le m$. Represent $b$ and $r$ using divisors of $m$, then scale the first sum by $t$. Its terms are at least $t$, whereas those in the second sum are smaller.

Take

$$
M=6d5^a,\qquad d\in\lbrace1,7,11,17\rbrace,\qquad a\ge1.
$$

We claim that $Mt$ is practical for $1\le t\le12M/5$. The divisors $1,2,3,6$ cover $12$. Successive layers of these divisors times $5^j$ cover through $B=12(1+5+\cdots+5^a)=15\cdot5^a-3$. Indeed at each step the sums $5b+[0,12]$ overlap, and the unscaled divisors are prime to five. For $d>1$ the same divisor set and its $d$-fold multiple are disjoint. The intervals $db+[0,B]$ for $0\le b\le B$ overlap since $d\le17$. Thus $M$ covers $B$ for $d=1$ and $(1+d)B$ otherwise. Both bounds are at least $12M/5$, proving the claim.

It now suffices to find a polygonal sum $z\equiv n\pmod M$ with $z<n$ whenever $n\le12M^2/5$. Then $t=(n-z)/M$ is in the required range.

## Small representatives at large moduli

Assume $a\ge4$ and set $L=M/25$. Use $Q(u)=P_s(u)$ for even $s$ and $Q(u)=P_s(2u)$ for odd $s$, so that $Q(u)=Au^2-B'u$ has integer coefficients with $A>0$, $B'\ge0$. Put $D=Q'$.

Two finite residue calculations are needed. Here are the full ranges and tests to reproduce them for each order.

* For $m=6,42,66,102$, form $Q(x)+Q(y)\bmod m$ for $0\le x,y<m$. The respective numbers of distinct residues are $6,42,66,102$.
* For each $0\le x,y<25$, form the residues $D(x)h+D(y)l\bmod25$ with $0\le h,l<10$ and $A((h+1)^2+(l+1)^2)\le520$. Retain $(x,y)$ if there are 25 distinct residues. The sums $Q(x)+Q(y)$ of the retained pairs cover all 25 classes modulo 25.

Apply the Chinese remainder theorem to choose a pair for $n$ modulo $6d\cdot25$ satisfying the second test. If the congruence holds modulo $N=6d\cdot5^j$ with $j\ge2$, adding $Nh,Nl$ to the arguments changes the sum modulo $5N$ by $N(D(x)h+D(y)l)$. The test permits any needed correction and the arguments stay fixed modulo 25. Lift until $N=L$, then reduce both arguments into $[0,L)$.

Since $25\mid L$, the same linear formula works modulo $25L$. Choose the final $h,l$ by the second test. The resulting sum satisfies

$$
z=Q(x+Lh)+Q(y+Ll)\le520L^2<5M^2/6.
$$

This proves representation throughout $5M^2/6\le n\le12M^2/5$.

## Joining the intervals

For $D_0=6\cdot5^a$, take successive moduli $5,7,11,17,25$ times $D_0$. Each consecutive pair of factors $u,v$ satisfies $25v^2\le72u^2$, so the intervals overlap. The last modulus is the first at the next scale. Starting at $a=4$ leaves only $n\le12\cdot18750^2/5=843{,}750{,}000$.

For this initial range form $P_s(x)+P_s(y)\bmod M$ for $0\le x,y\le H$. In each row all $M$ residues occur for every order. The lower endpoint exceeds $2P_{10}(H)$ and the upper endpoint equals $12M^2/5$.

| $M$ | $H$ | First $n$ | Last $n$ |
| ---: | ---: | ---: | ---: |
| 750 | 223 | 400,001 | 1,350,000 |
| 3,750 | 411 | 1,350,001 | 33,750,000 |
| 18,750 | 1,204 | 33,750,001 | 843,750,000 |

Finally start with the set of multiples $mt$ for $1\le t\le T$, using $(m,T)=(6,12),(30,72),(150,300)$ and $(2^j,\min(2^{j+1},32))$ for $0\le j\le5$. All are practical by the preceding argument and binary expansion. Twice replace the current set by the union of its translates by $P_s(i)$, $0\le i\le633$, discarding entries above $400{,}000$. For each order the final set has $400{,}000$ distinct positive entries. This completes the proof.

Lean verifies the divisor sums, the finite covers, the lifts and the overlapping intervals for all six orders. Discovered using GPT-6.2 Astra.

## Reference

1. S. T. Somu and D. V. K. Tran. [On sums of practical numbers and polygonal numbers](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). *Journal of Integer Sequences* **27** (2024), article 24.5.1, §§4–5.
