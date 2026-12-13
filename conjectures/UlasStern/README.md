# Proof of Ulas’s Conjecture 4.4 on real zeros of Stern polynomials

**Abstract.** The Stern polynomials in Ulas's Conjecture 4.4 are strictly positive on the real line. A norm identity also determines all primes dividing their values at integers. They are precisely the primes congruent to one modulo three, and every one already occurs at index $19$.

## The family

The Stern polynomials are defined by

$$
B_0=0,\qquad B_1=1,\qquad B_{2j}=tB_j,\qquad B_{2j+1}=B_j+B_{j+1}.
$$

Ulas [1] conjectured that $B_{h_n}$ has no real zero for

$$
h_n=\frac23(2^{2n}-1)(2^{2n+1}+1)+1,\qquad n\ge0.
$$

The first quadratic identity in the proof of [1, Theorem 3.1] already suggests positivity. Set $j=(4^n-1)/3$, $X=B_j(t)$ and $Y=B_{j+1}(t)$. Completing the square in that identity gives $4B_{h_n}=(2Y+(t+2)X)^2+3t^2X^2$. If $t\ne0$, the binary steps on consecutive values are invertible, so $X,Y$ cannot vanish together. At $t=0$ all odd indices give one.

We derive a second form that works over any commutative ring and also accounts for the prime divisors.

## The two blocks

Appending a binary digit to $j$ takes $(x,y)=(B_j,B_{j+1})$ to $(tx,x+y)$ for digit zero and $(x+y,ty)$ for digit one. The binary word for $h_n$ is $(10)^n(01)^n1$, as summing the two geometric progressions of powers of four shows. The block $10$ acts by

$$
M(x,y)=(tx+ty,x+(1+t)y),
$$

and $01$ acts by $JMJ$ with $J(x,y)=(y,x)$. The relation $M^2=(2t+1)M-t^2I$ gives $M^n=aM+bI$ where $(a,b)$ starts at $(0,1)$ and undergoes $n$ updates

$$
(a,b)\longmapsto((2t+1)a+b,-t^2a).
$$

Set $u=b+(t+1)a$ and $v=ta$. The first block of $n$ repetitions sends $(0,1)$ to $(v,u)$. Applying $JM^nJ$ and adding the two coordinates for the final digit gives

$$
B_{h_n}(t)=u^2+uv+v^2.
$$

Over any field $u,v$ cannot vanish together. For $t\ne0$ the update has determinant $t^2$ and $u=v=0$ would force $a=b=0$. For $t=0$ the update preserves $a+b=1$. Over the reals, $4B_{h_n}=(2u+v)^2+3v^2$ therefore proves strict positivity.

## Prime divisors

Suppose a prime $p$ divides $B_{h_n}(t)$ for some integer $t$. In $\mathbb F_p$ the norm identity forces $v\ne0$, since otherwise $u=0$ as well. Thus $z=u/v$ satisfies $z^2+z+1=0$. Unless $p=3$, this means $z$ has order three and $3\mid p-1$.

In characteristic three the norm is $(u-v)^2=(a+b)^2$. At $t=0,-1$ the update preserves $a+b=1$. At $t=1$ it sends $(a,b)$ to $(b,-a)$, cycling through the four signed coordinate vectors. In all cases the norm equals one.

Conversely, if $p\equiv1\pmod3$, take an element $\zeta$ of order three in $\mathbb F_p^\times$. For $t=(\zeta-1)^{-1}$ we have

$$
(\zeta-1)^2 B_{19}(t)=(\zeta-1)^2(3t^2+3t+1)=\zeta^2+\zeta+1=0.
$$

As $19=h_1$, any integer representative of $t$ proves the converse within the family.

Lean verifies the norm over commutative rings, positivity over $\mathbb R$ and both prime-divisor equivalences, for the whole family and for index $19$ alone. Discovered using GPT-6.2 Astra.

## Reference

1. M. Ulas. [Strong arithmetic property of certain Stern polynomials](https://arxiv.org/abs/1909.10844). arXiv:1909.10844 (2019), Theorem 3.1 and Conjecture 4.4. [Published version](https://publi.math.unideb.hu/paper/2376), *Publicationes Mathematicae Debrecen* **96** (2020), 401–422.
