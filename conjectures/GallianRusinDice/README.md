# Proof of Gallian and Rusin’s conjecture on 105-sided solution dice

**Abstract.** Exactly 40 labelings of a 105-sided die can occur in a game with the ordinary sum distribution. Each is a sum of three arithmetic progressions, and each occurs in a game of three dice. A norm estimate for odd face counts reduces games of arbitrary length to a finite calculation.

## A description by progressions

A die has equally likely faces with positive integer labels. We identify labelings up to permutation. A *solution die* occurs among $n\ge 2$ independent dice, each with the same number $m$ of faces, whose sum has the same distribution as the sum of $n$ ordinary dice labeled $1,\ldots,m$.

Gallian and Rusin [1, p. 259] conjectured that their lower bound of 40 is exact for $m=105$. Chao and coauthors [2] classified games of two dice when the face count is a product of three distinct primes. Here the number of dice is unrestricted.

**Theorem.** A 105-sided die is a solution die if and only if its multiset of labels is

$$
1+ai+bj+ck,\qquad 0\le i<3,\quad 0\le j<5,\quad 0\le k<7,
$$

with one face per integer triple and positive divisors $a\mid35$, $b\mid21$, $c\mid15$. These 64 choices yield 40 distinct dice. Each has two companions that complete a game.

For instance, $(a,b,c)=(1,3,15)$ gives the ordinary die by mixed radix expansion. For $(1,1,1)$ the labels occupy just the interval from 1 to 13.

## An odd face count bounds multiplicities

Write $S_m(X)=1+X+\cdots+X^{m-1}$ and encode a die by $P(X)=\sum_f X^{f-1}$ over its faces. A game gives a product of $n$ such polynomials equal to $S_m^n$. Their positive integer leading coefficients multiply to one, so each die in a game is monic. Write $\Phi_d$ for the $d$-th cyclotomic polynomial. Since $S_m=\prod_{d\mid m,\ d>1}\Phi_d$, unique factorization forces each solution die to be a product of these irreducible factors.

Suppose $m$ is odd, $d>1$ divides $m$, and a solution die has $P=\Phi_d^e D$ with $e$ a nonnegative integer and $D\in\mathbb Z[X]$. If $z$ is a primitive $d$-th root, then $-z$ is not an $m$-th root, so $P(-z)\ne0$. Yet $\Phi_d(-X)-\Phi_d(X)$ has even coefficients. Thus $P(-z)/2^e$ is a nonzero algebraic integer. Its norm, taken over the primitive $d$-th roots, has absolute value at least one. For some such $z$ we must have

$$
2^e\le |P(-z)|\le P(1)=m.
$$

In particular the exponents for $m=105$ are at most six, independently of $n$.

## The finite classification

For a prime $p$, $\Phi_p(1)=p$. The three prime indices $3,5,7$ thus account for the full product $S_{105}(1)=105$. All remaining factors take positive integer values at one, so those values are one. Hence $P(1)=105$ forces $\Phi_3,\Phi_5,\Phi_7$ to occur once each. Let $v$ record the remaining exponents in order $15,21,35,105$. The following calculation specifies both the enumeration and the test for companions.

1. For each $v\in\lbrace0,\ldots,6\rbrace^4$ form $P_v=\Phi_3\Phi_5\Phi_7\prod_d\Phi_d^{v_d}$, with the product over the four remaining indices. Discard it if any of the lowest 48 digits of $P_v(256)$ in base 256 is at least 128. Every die survives, since its coefficients are its digits and sum to 105.
2. The survivors number $12,16,12$ for $v_{15}=0,1,2$ respectively, with none for larger values. Expanding each gives only nonnegative coefficients. Denote the 40 vectors by $T$. Both steps use the recursion $\Phi_d(X)=(X^d-1)/\prod_{s\mid d,\ s<d}\Phi_s(X)$.
3. For each $v\in T$, run through $u\in T$ and test whether $3\mathbf 1-v-u\in T$. All 40 tests have a witness. The corresponding products multiply to $S_{105}^3$, so every candidate is realized.
4. For each divisor triple form the vector whose coordinate at $d$ counts the pairs $(r,h)$ among $(3,a),(5,b),(7,c)$ with $r\mid d$ and $d/r\mid h$. Removing duplicates gives exactly $T$.

The last test follows from $S_r(X^h)=(X^{rh}-1)/(X^h-1)$ and $r\nmid h$. Its cyclotomic factors have indices $rs$ for $s\mid h$. Hence the vector describes precisely the product $S_3(X^a)S_5(X^b)S_7(X^c)$, which encodes the claimed labels. Unique factorization distinguishes the 40 multisets.

**Formal verification.** Lean checks the odd-order bound and the finite certificates, proves the equivalence with the progression formula, and verifies the count and the three-dice realization. Discovered using GPT-6.2 Astra.

## References

1. J. A. Gallian and D. J. Rusin. [Cyclotomic polynomials and nonstandard dice](https://doi.org/10.1016/0012-365X(79)90161-4). *Discrete Mathematics* **27** (1979), 245–259.
2. Y. Chao, J. Gabel, C. Larson and G. D. Nasr. [Revisiting dice relabeling using cyclotomic polynomials](https://doi.org/10.54550/ECA2025V5S2R9). *Enumerative Combinatorics and Applications* **5** (2025), S2R9. [Preprint](https://arxiv.org/abs/2408.10331).
