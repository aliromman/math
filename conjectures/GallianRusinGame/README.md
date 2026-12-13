# Proof of Gallian and Rusin’s conjecture on the maximum game-size of 30-sided dice

**Abstract.** Exactly 44 different 30-sided dice can occur in games with the ordinary sum distribution. Of these, 43 can play in a game of three dice. The remaining die needs four. The key is a bound on cyclotomic multiplicities that is independent of the number of dice in the game.

## The problem

An $m$-sided die is a multiset of $m$ positive integers. Its faces are equally likely. A game consists of $n\ge 2$ such dice, rolled independently, whose sum has the same distribution as the sum of $n$ ordinary dice with labels $1,\ldots,m$. A *solution die* occurs in some game. Its *game-size* is the least such $n$.

Gallian and Rusin [1, pp. 256–257, 259] reported a die of game-size four for $m=30$ and conjectured that four is maximal. Their upper bound was 870, and they knew at least 44 solution dice. The classification of two-dice games in [2] leaves open the possibility of new dice in larger games.

**Theorem.** For $m=30$ there are exactly 44 solution dice. Exactly one has game-size greater than three. Its game-size is four and its face counts for labels $1,\ldots,14$ are

$$
(1,0,2,2,3,3,4,4,3,3,2,2,0,1).
$$

## Bounding a single die

Encode a die by $P(X)=\sum_f X^{f-1}$, summing over faces. Multiplication counts sums, so a game is exactly a factorization of $S_m^n$ into $n$ dice, where $S_m=1+X+\cdots+X^{m-1}$. The positive integer leading coefficients multiply to one, so each die in a game is monic. Its irreducible factors must therefore come from $S_m=\prod_{d\mid m,\ d>1}\Phi_d$, where $\Phi_d$ is the $d$-th cyclotomic polynomial.

Let $P$ represent a solution die. Suppose $d>1$ divides $m$, $\Phi_d^e$ divides $P$ for some integer $e\ge0$, and $\ell$ is a prime coprime to $m$. Then

$$
\ell^e\le m^{\ell-1}.
$$

Indeed, take the product of $|P(z)|$ over the primitive $d\ell$-th roots $z$. Each value is at most $P(1)=m$. For the factor $P/\Phi_d^e$ the product is the absolute value of a nonzero integer resultant, since no such $z$ is an $m$-th root. For $\Phi_d$ the product is at least $\ell^{\varphi(d)}$. To see this, reverse the order of the resultant and use

$$
\Phi_{d\ell}(X)=\Phi_d(X^\ell)/\Phi_d(X)\equiv\Phi_d(X)^{\ell-1}\pmod\ell.
$$

At each primitive $d$-th root the value of $\Phi_{d\ell}$ is thus $\ell$ times an algebraic integer. Their product is divisible by $\ell^{\varphi(d)}$ and nonzero. This lower bound suffices in place of the exact formula [3]. Comparing with $m^{(\ell-1)\varphi(d)}$ gives the claim.

## Counting and completing the games

Take $\ell=7$. Since $7^{11}>30^6$, all multiplicities are at most ten. For each prime $p$, $\Phi_p(1)=p$. Since $S_{30}(1)=2\cdot3\cdot5$, the four remaining cyclotomic factors have positive integer values at one whose product is one. Thus $P(1)=30$ forces the multiplicities of $\Phi_2,\Phi_3,\Phi_5$ to be one each. Write $v$ for the four other multiplicities, in order $6,10,15,30$, and $P_v$ for the resulting product.

The following finite calculation uses only integer arithmetic. For each of the $11^4$ vectors compute $P_v(256)$. Reject a vector if any of its lowest 16 base-256 digits is at least 128. A die cannot fail this test, since its coefficients are its digits and sum to 30. Expand the surviving products and retain those with all coefficients nonnegative. Call the resulting set $T$. For reproducibility, all the factors can be computed in increasing order from $\Phi_d=(X^d-1)/\prod_{a\mid d,\ a<d}\Phi_a$.

Grouped by first coordinate $0,1,2,3$, the digit test leaves $12,16,12,4$ vectors respectively, and none with larger first coordinate. All pass the coefficient test. Distinct vectors give distinct dice by unique factorization.

A vector $v$ in $T$ plays in a game of three exactly when $3\mathbf 1-v-u$ belongs to $T$ for some $u\in T$, since the exponents must sum to three in every coordinate. Testing each of the 44 choices of $u$ for each $v$ leaves just $v=(3,0,0,0)$ without a pair. It cannot occur in any shorter product either, since one could pad that product with ordinary dice.

For this exception take two copies of $(0,1,1,1)$ and one of $(1,2,2,2)$. All belong to $T$, and the four vectors sum to $4\mathbf 1$. This realizes the last die. Expanding $\Phi_2\Phi_3\Phi_5\Phi_6^3$ gives the stated counts.

**Formal verification.** Lean proves the auxiliary-prime bound, checks the finite products and companion tests, and proves the count, the unique exception and the maximum game-size. Discovered using GPT-6.2 Astra.

## References

1. J. A. Gallian and D. J. Rusin. [Cyclotomic polynomials and nonstandard dice](https://doi.org/10.1016/0012-365X(79)90161-4). *Discrete Mathematics* **27** (1979), 245–259.
2. Y. Chao, J. Gabel, C. Larson and G. D. Nasr. [Revisiting dice relabeling using cyclotomic polynomials](https://doi.org/10.54550/ECA2025V5S2R9). *Enumerative Combinatorics and Applications* **5** (2025), S2R9. [Preprint](https://arxiv.org/abs/2408.10331).
3. T. M. Apostol. [Resultants of cyclotomic polynomials](https://doi.org/10.1090/S0002-9939-1970-0251010-X). *Proceedings of the American Mathematical Society* **24** (1970), 457–462.
