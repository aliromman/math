# When a subgroup construction beats Bajnok’s prediction

For $q\ge3$, the 19-element example modulo 444 works in $\mathbb Z_{12q}$
exactly when every prime factor of $q$ is at least 37. In each of these groups
the construction has **34** restricted sums, the conjecture predicts **35**,
and the ordinary minimum is **36**.

Both the subgroup and the number of full cosets can vary. For example, in
$\mathbb Z_{4p^2}$ with $p$ an odd prime, take $m=2p(2r+1)+1$ and
$1\le r<p/2$. The construction has $2m-4$ restricted sums. It beats the
prediction **if and only if $4(2r+1)\le p$**. The first instance has 79
residues modulo 676, with 154 restricted sums against a prediction of 155.

## The construction

Write $2^{\wedge}A=\{x+y:x,y\in A,\ x\ne y\}$. Let $H=q\mathbb Z_{hq}$
have order $h\ge3$. Take all of the cosets $0+H,\ldots,(r-1)+H$, and in
$r+H$ take $r+qC$, where $C$ is any nonempty subset of $\mathbb Z_h$.
For $1\le r$ and $2r<q$, the resulting set $A$ satisfies

$$
|A|=rh+|C|,\qquad |2^{\wedge}A|=2rh+|2^{\wedge}C|.
$$

The sum cosets $0$ through $2r-1$ are full. Every element of $H$ is a sum
of two distinct elements of $H$. For a nonzero sum use $0+x$, and for zero
use $1+(-1)$ in subgroup coordinates. For indices $1$ through $r-1$, add
the full coset of that index to coset zero. For indices $r$ through $2r-1$,
add one point of the last coset to a full coset. Only two points in the last
coset can reach index $2r$, where they give a copy of $2^{\wedge}C$.
If $r<q\le2r$, the full sum cosets cover the whole group.
[Coset identity and wraparound proof](Layers.lean)

This also gives the exact minimum among all sets of this form. For a last
coset with $c$ points it is $2rh+\widehat\rho(h,c)$, where
$\widehat\rho(h,c)$ is the restricted minimum inside the subgroup.
[Minimum over the choice of the last coset](Family.lean)

## General theorem

Let $s$ be positive and even, with an odd divisor greater than one. Choose
$b,r\ge1$ and $q>2r$. Put

$$
h=2sb,\qquad n=hq,\qquad k=2rb+1,\qquad t=ks,\qquad m=t+1.
$$

There is an explicit $m$-element set in $\mathbb Z_n$ with exactly $2m-4$
restricted sums. It beats Conjecture 9 exactly when

$$
k\nmid q
\quad\text{and}\quad
2(t\bmod d)\le d+1\quad\text{for every positive divisor }d\mid n.
$$

When both conditions hold, the prediction is $2m-3$. Thus the true
restricted minimum is **at most** $2m-4$.
[Lean statement](FamilyStatement.lean) · [Proof](Family.lean)

**The set in the last coset.** Write $s=ed$ with $d=2u+1\ge3$ odd.
Then $e\ge2$. In $\mathbb Z_{2s}$, write a residue as $i+2ex$ with
$0\le i<2e$ and $x\in\mathbb Z_d$. Fill cosets $1,\ldots,e-1$.
In coset zero use $x=0,\ldots,u$. In coset $e$ use $x=u,\ldots,2u$.
This is Bajnok’s construction with two partly filled end cosets. It has
$(e-1)d+2(u+1)=s+1$ elements. [Bajnok, Proposition 6](https://arxiv.org/pdf/1305.2141)

Every nonzero sum coset is full. Below $e$, add coset zero to a full coset.
Above $e$, add coset $e$ to a full coset. At $e$, use the full cosets $1$
and $e-1$. When these coincide, two distinct elements still give every
subgroup sum. In sum coset zero, the lower end gives precisely the coordinates
$1,\ldots,d-2$. The upper end gives the same interval, since its two shifts
by $u$ and the carry from $e+e$ contribute $2u+1=d$. Exactly two residues
are missing. Embed this set in $\mathbb Z_h$ by $x\mapsto bx$, and use it
in the last coset. The coset identity gives $rh+s+1=m$ points and
$2rh+2s-2=2m-4$ sums. [Proof of the two missing sums](HalfSet.lean)

**Comparison with the prediction.** Let $\rho(n,m)$ be the ordinary minimum,
where equal summands are allowed. For $m=t+1\le n$, the divisor formula is

$$
\rho(n,t+1)=\min_{d\mid n} F_d,\qquad
F_d=(2\lfloor t/d\rfloor+1)d=2t+d-2(t\bmod d).
$$

For the upper bound, place $t+1$ elements in $\lfloor t/d\rfloor+1$
consecutive cosets of the subgroup of order $d$. For the lower bound, take
the stabilizer of $A+A$ and let its order be $d$. The set $A$ meets at least
$\lfloor t/d\rfloor+1$ of its cosets. Kneser’s theorem gives
$|A+A|\ge2|A+H|-d\ge F_d$. This proves the formula for the same ordinary
minimum that appears in the conjecture. [Divisor formula in Lean](Divisors.lean) ·
[Bajnok, Theorem 2 and Conjecture 9](https://arxiv.org/pdf/1305.2141)

Here $m$ is odd and $m-1$ has an odd factor greater than one. Thus the
exceptional branch of Conjecture 9 applies exactly when $2t\mid n$.
Since $\gcd(2rb+1,b)=1$, this is equivalent to $k\mid q$. On the other
branch the prediction is $\min(\rho(n,m),2t-1)$. It exceeds $2t-2$ precisely
when every $F_d\ge 2t-1$, which gives the stated remainder test.

## Which sizes and moduli occur?

**A test using only $n$ and $m$.** For $3\le m\le n$, put $t=m-1$.
Allow any subgroup of order $h\ge3$ for the full cosets. In the last coset
use any $\lfloor \ell/2\rfloor+1$ points in a subgroup of order $\ell\mid h$.
A counterexample of this form exists if and only if all three conditions hold.

1. $n=2N$ and $g=\gcd(t,N)$ is even with an odd divisor greater than one.
2. $t/g$ is odd and at least three.
3. Every $d\mid n$ satisfies $2(t\bmod d)\le d+1$.

These conditions also give the set. Choose $s=g$, $b=1$, $r=(t/g-1)/2$,
and $q=N/g$. The test at $d=n$ implies $t\le N$, so $2r<q$.
The two integers $t/g$ and $N/g$ are coprime, so the exceptional branch
cannot apply. Conversely, any winning lift has $s\mid g$ and $t/g\mid k$.
Thus $g$ has the required even and odd factors and $t/g$ is odd. If $t/g=1$,
then $2t\mid n$, which rules out a win. The ordinary divisor formula gives
the last condition in both directions. [Explicit witness](Pairs.lean) ·
[Equivalence for every choice of the last set](HalfCaps.lean)

**Why another half-filled set cannot give more pairs.** For
$C\subseteq\mathbb Z_\ell$ of size $\lfloor\ell/2\rfloor+1$, at most two
sums are missing. If $\ell$ is a power of two, at most one is missing.
These are lower bounds of Gallardo, Grekos, Habsieger, Hennecart, Landreau,
and Plagne. Here is the character argument used in the formalization.
[Gallardo et al., 2002](https://doi.org/10.1112/S0024610701003040)

If $z$ is missing, every $x\in C\cap(z-C)$ satisfies $2x=z$. This equation
has at most $L=2|C|-\ell$ solutions, since $L$ is one for odd $\ell$ and
two for even $\ell$. Counting gives
$|C\cap(z-C)|=L$ and $C\cup(z-C)=\mathbb Z_\ell$. Sum $\chi(2x)$ over the
two sets for any character $\chi$. With $X=\chi(z)$, inclusion-exclusion gives

$$
F+GX^2=U+LX,\qquad
F=\sum_{x\in C}\chi(2x),\quad G=\sum_{x\in C}\chi(-2x),\quad
U=\sum_{x\in\mathbb Z_\ell}\chi(2x).
$$

Since $L>0$, this polynomial has at most two roots. A faithful character
separates the residues. For the power-of-two case, two missing residues
with equal squared character values must have equal character values by
the same identity. Apply this observation to successive powers of the
faithful character, starting at the constant character and working down
by factors of two. The two residues must coincide. [Character proof](HalfCaps.lean)

For odd $\ell$, even two missing inner sums leave at least $2m-3$ sums
after lifting. For even $\ell=2s$, a win requires exactly two missing
inner sums. This rules out powers of two. If $s$ is odd, both $n$ and $m$
are even, so the prediction is already at most $2m-4$. The remaining
orders are exactly those for which the explicit end construction gives
two missing inner sums.

The smallest modulus for the entire family is **444**, attained at $m=19$.
For a smaller modulus the test gives $n=2N$ with $N\le221$ and $t\le N$.
For every such pair that passes the two gcd conditions, Lean checks a divisor
that violates the remainder condition. [Lower bound](Pairs.lean) ·
[Attaining example](Twelve.lean)

* **Input sizes.** The construction gives counterexamples in arbitrarily
  large groups for exactly the sizes $m=1+2avw$ with $a\ge1$ and odd
  $v,w\ge3$. Indeed, $k$ is one odd factor of $m-1$ and $s$ supplies another.
  Conversely take $s=2av$, $b=1$, and $r=(w-1)/2$. Every $q>1$ whose prime
  factors are all at least $2t-1$ works. Such $q$ has no factor $k$. Each
  divisor of $2sq$ below $2t-1$ divides $2s$, hence divides $2t$, so its
  remainder is zero or half the divisor. Larger divisors pass the test
  directly. [Size criterion and arbitrarily large prime indices](Family.lean)

* **All choices inside the order-12 subgroup.** For any $r\ge1$ and
  $q>2r$, a nonempty last coset can win only if its contents are a translate
  of $C_1=\{0,1,4,5,6,9,10\}$. In that case the criterion is exactly the
  one above with $s=6$ and $b=1$. To verify this, check all $2^{12}$
  subsets $C$ once. At size seven the minimum is ten and its minimizers are
  exactly the translates of $C_1$. At every other positive size $c$, either
  $|2^{\wedge}C|\ge2c-3$ or some $d\mid12$ has
  $F_d(c-1)\le|2^{\wedge}C|$, with $F_d(t)=(2\lfloor t/d\rfloor+1)d$.
  In the latter case $F_d(12r+c-1)=24r+F_d(c-1)$, so the ordinary minimum
  rules out a win. The finite computation covers the subgroup only.
  [Kernel-checked classification](Twelve.lean)

* **Nineteen points.** Take $r=1$. If every prime factor of $q$ is at least
  37, then $3\nmid q$ and every divisor of $12q$ smaller than 36 divides 12.
  The divisor formula gives $\rho(12q,19)=36$, with equality at $d=12$.
  Conversely, $3\mid q$ triggers the exceptional branch. For a prime factor
  $p=2,5,7,11,13,17,19,23,29,31$ of $q$, respectively, a divisor of $12q$ is
  $24,20,21,22,26,34,19,23,29,31$. Each lies between 19 and 34, so its
  ordinary candidate is at most 34. This proves that 444 is the first modulus
  in this family. [Exact threshold and ordinary minimum](Twelve.lean)

* **Prime squares.** Take $s=2p$, $b=1$, $q=p$ and $k=2r+1$. If $4k\le p$,
  every divisor of $4p^2$ either divides $4p\mid2t$ or is at least
  $p^2\ge2t$. Thus every $F_d\ge2t$, and $F_{4p}=2t$. Conversely, a win
  forces $k<p$, since $k\le p$ and $k=p$ triggers the exceptional branch.
  Now $t=2kp<2p^2$. The test at $d=2p^2$ gives $4kp\le2p^2+1$, hence
  $2k<p$ by divisibility and oddness. Now $t<p^2$, and the test at $d=p^2$
  gives $4kp\le p^2+1$, hence $4k\le p$. [Sharp prime-square criterion](PrimeSquare.lean)

## Scope and verification

The pair classification covers every half-plus-one subset of an inner
subgroup. For a last coset of order 12 it also covers every other size of
the subset. For general last cosets of other sizes, the coset identity
reduces the problem to the restricted minimum in their subgroup. A smaller
restricted sumset among other subsets of the ambient group remains possible.

Bajnok gave the set $C_1$, the two-end construction, and the conjectured
formula. The ordinary divisor formula is due to Eliahou, Kervaire, and
Plagne. The formal proof uses the Kneser modules by Mantas Bakšys and Yaël
Dillies. The lift and the arithmetic classifications extend the single
example in PR #115. A search of Bajnok’s paper, his later survey, and work
on restricted double sumsets did not locate these classifications.
Discovered using GPT-6.2 Astra. [Original paper](https://doi.org/10.1007/s10474-015-0546-1) ·
[Later survey](https://arxiv.org/abs/1512.03038) ·
[Kneser formalization](https://github.com/gdahia/ExtendingPollardForTRepresentableSums/tree/a8c8de3accd525025d9c5c17c9018b8a0d6dd57e/ExtendingPollardForTRepresentableSums/Kneser) ·
[Original 19-element example](https://github.com/aliromman/math/pull/115)

Run `python3 scripts/verify.py --fetch-cache` from a clean checkout. This
builds the pinned Lean 4.36.0 project, replays the research modules in the
kernel, and checks the exact axiom contracts. [Axiom contracts](axioms) ·
[Repository verification instructions](../../README.md#verification)
