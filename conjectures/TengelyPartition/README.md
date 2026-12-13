# Proof of Tengely and Ulas’s Conjecture 4.6 on equal values of restricted partition functions

**Abstract.** Let $P_a(n)$ count partitions of $n$ with parts in $\lbrace1,2,a\rbrace$. For any integers $a,b\ge3$ we construct solutions to $P_a(x)=P_b(y)$ with both arguments above any prescribed bound. The construction uses progressions on which the partition functions become quadratics with zero constant term.

## The question

Tengely and Ulas [1, Conjecture 4.6] asked whether every pair $3\le a<b$ gives infinitely many positive solution pairs. Their Theorem 4.5 handles a subfamily in which both $a$ and $b$ are multiples of four. We prove simultaneous unboundedness, which implies the conjecture.

## Quadratic progressions

Once the multiplicity of $a$ is fixed, a remainder $m$ can be made from ones and twos in $1+\lfloor m/2\rfloor$ ways. For $0\le r<a$ and $t\ge1$, the argument $a(2t-1)+r$ therefore gives an even number of summands. In reverse order of multiplicity,

$$
P_a\bigl(a(2t-1)+r\bigr)
=\sum_{j=0}^{2t-1}\left(1+\left\lfloor\frac{aj+r}{2}\right\rfloor\right)
=at^2+ct,
$$

where pairing $j=2i,2i+1$ gives

$$
c=\left\lfloor\frac r2\right\rfloor+
\left\lfloor\frac{a+r}{2}\right\rfloor+2-a.
$$

We choose residues separately for $a$ and $b$, writing $d$ for the second linear coefficient. It remains to make $at^2+ct=bu^2+du$ with $t,u$ arbitrarily large together.

## Nonsquare product

Choose the last residues $a-1$ and $b-1$, giving $c=\lceil a/2\rceil$ and $d=\lceil b/2\rceil$. Let $X,Y$ be positive integers satisfying $X^2-abY^2=1$. Set

$$
t=bcY^2+dXY,\qquad u=adY^2+cXY.
$$

The cross terms cancel, leaving

$$
at^2+ct-bu^2-du=(bc^2-ad^2)Y^2(abY^2-X^2+1)=0.
$$

Pell's theorem supplies a positive solution since $ab$ is nonsquare. Taking successive powers of $X+Y\sqrt{ab}$ makes the second coordinate unbounded, hence both parameters grow without bound.

## Square product

The exponents of each prime in $a$ and $b$ have the same parity. Thus $a=gA^2$ and $b=gB^2$ for positive integers $g,A,B$. Put $t=Bj$, $u=Aj$ for any positive integer $j$. The quadratic terms agree, so we need $cB=dA$.

For $a=2h+1$ the possible values of $c$ are all integers from $1-h$ to $h+1$. For $a=2h$ they run from $2-h$ to $h$ in steps of two. These ranges follow directly from the two floors above.

If $g\not\equiv2\pmod4$, each of $a$ and $b$ is either odd or divisible by four, in either case permitting $c=d=0$. Otherwise write $g=2e$ with $e$ odd. Then $h=eA^2\ge A$ and $h\equiv A\pmod2$. Since $a\ge3$ we have $h\ge2$, so $c=A$ occurs. Likewise $d=B$ occurs. This proves the required equality for every $j$.

For instance $a=6$, $b=24$ permit $c=1$, $d=2$, giving

$$
P_6(24j-4)=P_{24}(48j-12)=24j^2+2j.
$$

Lean checks the count by multiplicities, the quadratic progressions, both parameter constructions and simultaneous unboundedness for all $a,b\ge3$. Discovered using GPT-6.2 Astra.

## Reference

1. S. Tengely and M. Ulas. [Equal values of certain partition functions via Diophantine equations](https://doi.org/10.1007/s40993-021-00293-7). *Research in Number Theory* **7** (2021), article 67, §4.
