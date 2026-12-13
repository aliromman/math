# Disproof of Sun’s Conjecture 3.10(ii) on simultaneous distinct differences and products in a circular order

**Abstract.** Four positive numbers can fail to admit a circular order with distinct adjacent products and distinct directed differences. We characterize all failures. The middle two numbers must be the harmonic and arithmetic means of the extremes, in that order. An example is $2,3,4,6$.

## The problem and a counterexample

Sun's Conjecture 3.10(ii) asks for a circular ordering of any $n>3$ distinct nonzero real numbers such that the $n$ products $x_i x_{i+1}$ are pairwise distinct and so are the $n$ differences $x_i-x_{i+1}$, with indices taken modulo $n$. The stated exception is a set $\lbrace s,-s,t,-t\rbrace$.

For $2,3,4,6$ the equality $2\cdot6=3\cdot4$ rules out placing 2 next to 6, since 3 and 4 would then also be adjacent. This forces the circle $(2,3,6,4)$ up to rotation and reversal. But $6-4=4-2$. Reversal negates both differences, so it cannot help. All four numbers are positive, which excludes Sun's exception.

## Why exactly two means occur

**Theorem.** For $0<a<b<c<d$, every circular order fails one of the two distinctness conditions if and only if

$$
b=\frac{2ad}{a+d},\qquad c=\frac{a+d}{2}.
$$

**Proof.** These identities are equivalent to $ad=bc$ and $a+d=2c$. Under the first equality, distinct products force $a,d$ to be opposite. The path between them through $c$ then repeats a difference by the second equality.

Conversely, suppose every order fails. Consider two circles.

* In $(a,c,b,d)$, the two negative differences coincide only if $a+d=b+c$. The two positive differences are unequal since $c-b<d-a$. A product can repeat only on disjoint edges, and $ac<bd$, leaving just $bc=ad$.
* In $(a,b,d,c)$ the products are distinct, since $ab<cd$ and $ac<bd$. A repetition among the two negative differences requires $a+d=2b$, and among the two positive differences it requires $a+d=2c$.

The second circle rules out $a+d=b+c$, since $2b<b+c<2c$. The first now forces $ad=bc$. Consequently

$$
b<\sqrt{bc}=\sqrt{ad}\le\frac{a+d}{2},
$$

so only $a+d=2c$ remains. This proves the converse.

The classification concerns positive quadruples. It leaves Sun's sums-and-products assertion in part (i) separate.

**Formal verification.** Lean verifies the equivalence, the numerical counterexample and the failure of the conjecture with its stated exceptions. OpenAI Codex assisted with the example, classification and proof.

## Reference

Z.-W. Sun, [Some new problems in additive combinatorics](https://arxiv.org/pdf/1309.1679v9#page=12), *Nanjing University Journal of Mathematical Biquarterly* **36** (2019), 134–155. Conjecture 3.10(ii) in version 9 appears as 3.12(ii) in versions 6 and 8.
