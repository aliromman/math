# Proof of Karlovsky’s Conjecture 3 on attainment of the distinct-factor sum bound

**Abstract.** For $n=k+2\ge4$ distinct positive integers whose product is $F$ times their sum, Karlovsky's sum bound is attained exactly when $F+1$ is a multiple of $k!$ exceeding $k\cdot k!$. In each such case the maximizing tuple is unique up to permutation.

## When can equality occur?

Let $K=k!$, $t=k(k+1)/2$ and $F$ be a positive integer. Consider increasing positive integer tuples $x_1<\cdots<x_{k+2}$ with product $FS$, where $S$ is their sum. Karlovsky [1, (18)–(19)] conjectured both the bound

$$
S\le U=\frac{(F+1)(F+1+Kt)}K
$$

and the multipliers for which it is attained. The condition of distinctness is essential to the argument. Related estimates in [2, 3] allow repetitions.

**Theorem.** An increasing solution with $S=U$ exists if and only if $F=Ky-1$ for some integer $y>k$. In that case the unique maximizing tuple is

$$
(1,2,\ldots,k,y,F(t+y)).
$$

For five terms the criterion reads $F\equiv5\pmod6$ and $F\ge23$. The first such multiplier gives $(1,2,3,4,230)$.

## Proof

The two possible sources of strictness in the bound can be separated. Denote the last two entries by $y,z$ and let $Q,T$ be the product and sum of all entries except $z$. Set $d=Q-F$. Then $dz=FT>0$, so $1\le d\le(k+1)F$, using $T\le(k+1)z$. Also $S=QT/d$.

Put $C=Kt$ and $E=Q+C-KT$. The number $E$ measures how far the first $k$ entries depart from their least possible values. In fact, writing $u_i=x_i-i\ge0$ and expanding the product gives

$$
E=y\prod_{i=1}^k(i+u_i)-K\left(y+\sum_{i=1}^k u_i\right)
\ge K\sum_{i=1}^k\left(\frac yi-1\right)u_i.
$$

Since $y>k$, we have $E\ge0$ with equality precisely when all $u_i=0$. Now substitute $KT=Q+C-E$ and $Q=F+d$ to obtain

$$
Kd(U-S)=(d-1)\bigl(F(F+C)-d\bigr)+QE.
$$

The factor $F(F+C)-d$ is positive because $C\ge k+1$. Hence $S\le U$ and equality requires $d=1$ and $E=0$. The first $k$ terms are forced, and the last two must satisfy $F+1=Q=Ky$ and $z=FT=F(t+y)$.

Conversely these choices give $z>y>k$, $Q=F+1$ and $T=t+y$. Thus $Qz=F(T+z)$ and both terms in the displayed difference vanish. This yields a maximizing solution. Its uniqueness follows because $y=(F+1)/K$ is determined by $F$.

Lean checks the equality criterion for each solution and the existence of a maximizer attaining the bound exactly for the multipliers in Conjecture 3. Discovered using GPT-6.2 Astra.

## References

1. P. Karlovsky. [Diophantine equations relating sums and products of positive integers: computation-aided study of parametric solutions, bounds, and distinct-term solutions](https://doi.org/10.3390/math9212779). *Mathematics* **9** (2021), article 2779, §9.
2. J. Bukor, P. Filakovszky and J. T. Tóth. [On the Diophantine equation](https://journals.us.edu.pl/index.php/AMSIL/article/view/14169) $x_1x_2\cdots x_n=h(n)(x_1+\cdots+x_n)$. *Annales Mathematicae Silesianae* **12** (1998), 123–130.
3. C. Sándor and M. Zakarczemny. [Some notes on Erdős' last equation](https://doi.org/10.1007/s40993-025-00675-1). *Research in Number Theory* **11** (2025), article 94.
