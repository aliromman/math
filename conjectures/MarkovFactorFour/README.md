# Proof of the Evans–Veselov–Winn Factor 4 Conjecture for Markov polynomials

**Abstract.** Every coefficient in the critical triangle of a Markov numerator is divisible by four. We prove the congruence on a whole rectangle of exponents at once. In a truncated polynomial ring of characteristic four the numerator, up to a unit, is the sum of two terms that vanish on opposite sides of the rectangle.

## The critical triangle

The Markov transformation replaces one entry $Z$ of a triple by $(X^2+Y^2)/Z$. Starting at $(x,y,z)$ gives Laurent polynomials with homogeneous numerators in $u=x^2$, $v=y^2$, $w=z^2$. At a positive reduced slope $a/b$ the numerator has degree $a+b-1$ [1, §3]. Set $w=1$ and denote this specialization by $P_{a,b}$. Homogeneity identifies the coefficient of $u^iv^j$ with that of $u^iv^jw^{a+b-1-i-j}$.

**Theorem.** For all coprime positive integers $a,b$ and all $0\le i<a$, $0\le j<b$,

$$
4\mid [u^iv^j]P_{a,b}.
$$

Conjecture 8.1 of [1] restricts to $a\le b$ and $bi+aj>ab$. The factor is sharp. Evans, Veselov and Winn [1, §9] give coefficient $4$ at $(1,2)$ for slope $2/3$. The Pell family $a/b=n/(n+1)$ is treated in [2].

## Proof

Work in $R=(\mathbb Z/4\mathbb Z)[u,v]/(u^a,v^b)$. The monomials in the rectangle form a basis over $\mathbb Z/4\mathbb Z$, so it suffices to show that $P_{a,b}=0$ in $R$.

Put $L=1+u+v$ and $T_p=LP_p$ for a Farey vector $p$. Start with endpoints $(1,0),(0,1)$ and their sum $(1,1)$, with traces $L,L,L(u+v)$. A step retains one endpoint $p=(c,d)$ and replaces the other endpoint $q$ by $p+q$. The recurrence of [1, (8)] gives the new middle trace

$$
T_{2p+q}=T_pT_{p+q}-u^cv^dT_q.
$$

Every positive reduced slope occurs. Indeed, expressing the target in the two endpoints, a step subtracts the smaller coordinate from the larger until both are one.

Choose $s,t$ in the nilpotent ideal $I=(u,v)$ with $s(L-s)=u$ and $t(L-t)=v$. For instance, iteration of $s\mapsto u/(L-s)$ from zero stabilizes. The denominator is a unit and inputs equal modulo $I^k$ give outputs equal modulo $I^{k+1}$. The same argument gives $t$.

We claim

$$
T_{c,d}=s^c(L-t)^d+(L-s)^ct^d.
$$

The two summands are multiplicative under vector addition and their product is $u^cv^d$. Thus the cross terms in $T_pT_{p+q}$ cancel exactly with $u^cv^dT_q$. The endpoint values are immediate. The middle value is where the modulus matters. Write $\delta=L-1-s-t$. Adding the two root equations gives $(1-s-t)\delta=2st$, so $\delta\in 2R$. Direct expansion now gives

$$
L(u+v)-s(L-t)-(L-s)t=\delta(2+\delta)=0.
$$

This proves the claim by induction. Since $s\in uR$ and $t\in vR$, the first term at $(a,b)$ contains $s^a=0$ and the second contains $t^b=0$. Cancelling the unit $L$ proves the theorem.

Lean checks the Farey path, the trace identity and divisibility of integer coefficients for the full rectangle. Discovered using GPT-6.2 Astra.

## References

1. S. J. Evans, A. P. Veselov and B. Winn. [Arithmetic and geometry of Markov polynomials](https://amj.math.stonybrook.edu/Articles/250708-Winn/index.html). *Arnold Mathematical Journal* **12** (2026), no. 3, §§3, 8–9.
2. xzwwwwww. [Factor four for the Pell family](https://github.com/xzwwwwww/math/blob/93f15f5e04e25384d5eb3661bbfe53bac850f25f/Pell%E7%8C%9C%E6%83%B3/markov_pell_factor_four.pdf). Manuscript, revision 93f15f5.
