# Proof of Karlovsky’s Conjecture 2 on the sum bound for distinct positive factors

**Abstract.** We prove Karlovsky's upper bound for the sum of distinct positive integers whose product is a fixed integral multiple of their sum. The proof isolates the largest entry. The product of the remaining entries must exceed the multiplier, and the bound is sharp when the excess is one and the smallest entries are consecutive starting at one.

## The sum bound

Let $n=k+2\ge4$ and $F\ge1$ be integers. Consider the solutions in positive integers of

$$
x_1<\cdots<x_n,\qquad \prod_{i=1}^n x_i=FS,\qquad S=\sum_{i=1}^n x_i.
$$

The version allowing repeated terms has been studied through counts of solutions [2] and bounds on products for $F=n^h$ [3]. Distinctness gives the extra information $x_i\ge i$. Karlovsky [1, Conjecture 2] proposed the following improvement to the sum bound.

**Theorem.** Put $K=k!$, $t=k(k+1)/2$ and $C=Kt$. Then

$$
S\le\frac{(F+1)(F+1+C)}{K}.
$$

For instance five terms with $F=23$ have sum at most $240$, attained by $(1,2,3,4,230)$.

## Proof

Let $y=x_{k+1}$ and $z=x_{k+2}$. Write $Q,T$ for the product and sum of the terms up to and including $y$. The equation $Qz=F(T+z)$ implies that $d=Q-F$ is a positive integer, with

$$
dz=FT,\qquad d\le(k+1)F,\qquad S=\frac{QT}{d}.
$$

Here the inequality follows from $T\le(k+1)z$. To control $T$ in terms of $Q$, write $x_i=i+u_i$ for $1\le i\le k$. Discarding the terms of degree at least two gives

$$
Q=y\prod_{i=1}^k(i+u_i)\ge Ky+\sum_{i=1}^k\frac{Ky}{i}u_i
\ge K\left(y+\sum_{i=1}^k u_i\right)=KT-C.
$$

The second inequality is strict if any $u_i>0$, because $y>k$. Thus

$$
KS\le\frac{(F+d)(F+d+C)}d.
$$

Although the numerator grows with $d$, the expression is largest in the permitted range at $d=1$. Indeed

$$
d(F+1)(F+1+C)-(F+d)(F+d+C)
=(d-1)\bigl(F(F+C)-d\bigr)\ge0,
$$

since $C\ge k+1$ and $d\le(k+1)F$. This proves the bound.

The second factor is strictly positive. Equality therefore requires $d=1$ and $x_i=i$ for $i\le k$. Conversely, for any integer $y>k$, set $F=Ky-1$ and $z=F(t+y)$. Then $z>y$, $Q=F+1$ and $z=FT$. These entries solve the equation and attain the bound, proving sharpness for infinitely many multipliers at each order.

Lean verifies the bound and the necessary equalities. The converse construction and its uniqueness are formalized with Karlovsky's Conjecture 3. Discovered using GPT-6.2 Astra.

## References

1. P. Karlovsky. [Diophantine equations relating sums and products of positive integers: computation-aided study of parametric solutions, bounds, and distinct-term solutions](https://doi.org/10.3390/math9212779). *Mathematics* **9** (2021), article 2779, §9.
2. J. Bukor, P. Filakovszky and J. T. Tóth. [On the Diophantine equation](https://journals.us.edu.pl/index.php/AMSIL/article/view/14169) $x_1x_2\cdots x_n=h(n)(x_1+\cdots+x_n)$. *Annales Mathematicae Silesianae* **12** (1998), 123–130.
3. C. Sándor and M. Zakarczemny. [Some notes on Erdős' last equation](https://doi.org/10.1007/s40993-025-00675-1). *Research in Number Theory* **11** (2025), article 94.
