# Proof of Bagchi and Zhou-Zheng’s Conjecture 12 on sporadic shifts without triangular Diophantine pairs

**Abstract.** The shifts $2\cdot7^{6k+2}$, for $k\ge0$, are all $8$ modulo $9$. None turns the product of two distinct positive triangular numbers into a square. The obstruction comes from reducing modulo $8$ after restricting the odd prime factors of the triangular numbers.

## The question

Write $T_a=a(a+1)/2$. An integer $n$ admits a triangular Diophantine pair if there are positive integers $a,b$ with $T_a\ne T_b$ and an integer $c$ such that

$$
T_aT_b+n=c^2.
$$

Bliznac Trebješanin [2, Theorem 6] excludes the classes $2$ and $5$ modulo $9$. Individual exceptions occur in other classes [2, Proposition 7]. Bagchi and Zhou-Zheng [1, Conjecture 12] ask whether infinitely many exceptions lie outside the two excluded classes.

**Theorem.** No shift $2\cdot7^{2j}$ with $j\ge0$ admits a triangular Diophantine pair. In particular, infinitely many positive exceptions lie in the single class $8$ modulo $9$.

## Proof

Suppose $T_aT_b+2(7^j)^2=c^2$. Let $p$ be an odd prime dividing either triangular number. If $p\ne7$, reduction modulo $p$ shows that $(c/7^j)^2=2$ in the field of $p$ elements. By the supplementary law for $2$, we have $p\equiv\pm1\pmod8$. The exceptional prime $7$ already satisfies this congruence. This is the prime restriction of [2, Theorem 9] in the present case. Since these two residue classes are closed under multiplication, **every odd divisor** of either triangular number is $\pm1$ modulo $8$.

Halve the even member of the consecutive pair defining $T_a$. This writes $T_a=rs$ with $s=2r\pm1$ odd. If $r$ is even, it cannot be $2$ modulo $4$, for then $s$ would be $3$ or $5$ modulo $8$. Hence $4\mid r$. If $r$ is odd, both $r$ and $s$ are $\pm1$ modulo $8$. When $r\equiv1$, the two candidates for $s$ are $1,3$, and when $r\equiv-1$ they are $5,7$. Thus $s\equiv r$ and $rs\equiv1$ in the odd case.

Both $T_a$ and $T_b$ therefore belong to the multiplicatively closed set of residues $\lbrace 0,1,4\rbrace$ modulo $8$. Adding $2(7^j)^2\equiv2$ to their product gives $2,3$ or $6$, none a square.

Finally take $j=3k+1$. Since $7^3\equiv1\pmod9$, each resulting shift is congruent to $2\cdot7^2\equiv8\pmod9$. These shifts increase strictly with $k$.

Lean verifies the obstruction for every $j$, the infinitude of the positive family and the original conjecture over integer shifts. Discovered using GPT-6.2 Astra.

## References

1. S. Bagchi and C. Zhou-Zheng. [Diophantine m-tuples of triangular numbers](https://arxiv.org/abs/2608.27697v1). arXiv:2608.27697 (2026), §3.1, Conjecture 12.
2. M. Bliznac Trebješanin. [On Diophantine pairs and triples of triangular numbers](https://arxiv.org/abs/2603.29565v3). arXiv:2603.29565 (2026), §§3–4.
