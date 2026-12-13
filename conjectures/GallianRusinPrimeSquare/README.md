# Proof of Gallian and Rusin’s conjecture on solution dice with p²q faces

**Abstract.** For distinct primes $p,q$ exactly 22 dice with $p^2q$ faces can occur in games with the ordinary sum distribution. Each occurs in a game of three. The count is uniform in the primes because nonnegativity imposes two simple inequalities on the cyclotomic exponents.

Gallian and Rusin [1, p. 259] constructed 22 dice and asked whether their list was complete. Chao and coauthors classified the two-dice case [2, Theorem 4.6 of the preprint]. We allow any number $n\ge2$ of independent dice with equally likely faces, positive integer labels and repetitions. Two dice are identical if their label multisets agree.

## Classification

Write $\Phi_r$ for the $r$-th cyclotomic polynomial and $A_r=1+x+\cdots+x^{r-1}$. Encode each face labeled $i+1$ by a term $x^i$. A die is a *solution die* if its polynomial occurs in a product of $n$ dice equal to $A_{p^2q}^n$. This equality counts each possible sum with its multiplicity.

**Theorem.** The solution dice are precisely the products

$$
P=A_q A_p^a A_p(x^p)^b C^c D^d,\qquad C=\Phi_{pq},\quad D=\Phi_{p^2q},
$$

where the exponents are nonnegative integers satisfying

$$
a+b=2,\qquad c\le a+1,\qquad d\le b+\mathbf 1_{c>0}.
$$

Indeed, the five factors displayed are precisely the cyclotomic factors $\Phi_r$ for $r>1$ dividing $p^2q$. They are irreducible and their product is $A_{p^2q}$. In a game the positive integer leading coefficients multiply to one, so each die is monic. The first three factors take values $q,p,p$ at one. Thus $C(1)=D(1)=1$, since they are positive integers whose product is one. Evaluating a die at one now forces $A_q$ to occur once and $a+b=2$. The identities $A_p C=A_p(x^q)$ and $D=C(x^p)$ show that the linear coefficient of $P$ is $1+a-c$, giving the bound on $c$.

## Detecting an excess power of D

Since $A_p(x^p)D=A_p(x^{pq})$, multiplying a product containing $D$ by $A_p(x^p)$ removes one $D$ in degrees below $pq$. This operation preserves nonnegativity. Thus to exclude all excessive $d$ it suffices to find a negative coefficient below $pq$ at the first forbidden value.

**Case 1.** Suppose $c>0$ and $d=b+2$. Put $u=c-1$, $t=a-u$ and $B=A_p^t A_p(x^q)^u$. Pair $u$ copies of $C$ with $A_p$ and the last with $A_q$, using $A_p C=A_p(x^q)$ and $A_q C=A_q(x^p)$. Pair $b$ copies of $D$ with $A_p(x^p)$ and one with $A_q(x^p)$ to give $A_q(x^{p^2})$ from the latter pair. Since $(1-x^{p^2})D=(1-x^p)A_p(x^{pq})$, below degree $\min(p^2,pq)$ the product agrees with

$$
(1-x^p)B.
$$

There are six possibilities since $t+u\le2$. For $B=1,A_p,A_p(x^q),A_p(x^q)^2$ the coefficient at $p$ is negative. For $A_p^2$ use degree $2p-1$. For $B=A_p A_p(x^q)$ write $h=\lfloor p/q\rfloor$. Counting representations as $i+qj$ with $0\le i,j<p$ gives $h+1$ at $qh$ and $h$ at $p+qh$. The difference is $-1$ at $p+qh<2p$.

**Case 2.** Suppose $c=0$ and $d=b+1$. Set $s=p^2$, $U=A_p^{a+1}$ and $N=(a+1)(p-1)$. Cancelling geometric sums gives

$$
(1-x^s)P=(1-x^q)U A_p(x^{pq})^{b+1}.
$$

The support of $U$ is $[0,N]$ with $N<s$. Let $v_i$ be its coefficient at degree $i\bmod s$. Dividing by $1-x^s$ gives the coefficient $v_{q+j}-v_j$ at every degree $q+j<pq$ for $j\ge0$.

Suppose $N+1<\min(s,pq)$. Take $r=q\bmod s>0$ and $j=\max(0,N+1-r)$. Then $j\le N$ and $N+1\le r+j<s$, so the difference is negative. If $q<s$, then $q+j=\max(q,N+1)<pq$. Otherwise $j<s\le q$, which also suffices.

If $a\le1$ then $N+1\le2p-1<\min(s,pq)$. If both primes are odd then $N+1\le3p-2<\min(s,pq)$. Thus only $a=2$ with one prime equal to two remains. For $p=2$ the period is $(1,3,3,1)$. Take $j=2$ when $q\equiv1\pmod4$ and $j=1$ otherwise. For $q=2$ the coefficient at $2p-1$ in $(1-x^2)A_p^3$ is $2-2p$, as follows by expanding $(1+x)(1-x^p)^3/(1-x)^2$.

## Realizing the list

For $c>0$ use the first pairing above. There are now $b$ factors $A_p(x^p)$ and one $A_q(x^p)$ available to absorb copies of $D$. For $c=0$ the $b$ factors suffice. In either case we obtain three geometric sums, hence nonnegative coefficients summing to $p^2q$.

The inequalities give $7,8,7$ choices for $a=0,1,2$ respectively. To check completion, list the triples $(a,c,d)$ by taking $c=0,\ldots,a+1$ and $d=0,\ldots,2-a+\mathbf1_{c>0}$. For each listed triple $v$, run through this same list for $w$ and test membership of $(3,3,3)-v-w$. The numbers admitting a match are again $7,8,7$. The three $b$ exponents then also sum to three, as required. This realizes every product in a game of three. Unique factorization separates all 22 products.

**Formal verification.** Lean proves the coefficient obstructions for all distinct primes, checks the companion triples and establishes the classification, three-dice realization and count. Discovered using GPT-6.2 Astra.

## References

1. J. A. Gallian and D. J. Rusin. [Cyclotomic polynomials and nonstandard dice](https://doi.org/10.1016/0012-365X(79)90161-4). *Discrete Mathematics* **27** (1979), 245–259.
2. Y. Chao, J. Gabel, C. Larson and G. D. Nasr. [Revisiting dice relabeling using cyclotomic polynomials](https://doi.org/10.54550/ECA2025V5S2R9). *Enumerative Combinatorics and Applications* **5** (2025), S2R9. [Preprint](https://arxiv.org/abs/2408.10331).
