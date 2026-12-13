# Disproof of Sun’s Conjecture 3.3(ii) on distinct cyclic differences in finite abelian groups of odd order

**Abstract.** Delete any two elements from a finite abelian group of odd order at least five. No circular ordering of the remaining elements has pairwise distinct directed differences. The obstruction comes from the one nonzero group element that would have to be missing among the differences.

## The missing difference

Let $G$ have odd order $N$, and let $A\subseteq G$ have $n>2$ elements. In Conjecture 3.3(ii), Sun asks whether $n\nmid N$ guarantees a circular ordering $a_1,\ldots,a_n$ of $A$ in which the differences

$$
a_1-a_2,\ a_2-a_3,\ \ldots,\ a_n-a_1
$$

are pairwise distinct.

**Theorem.** If $N\ge5$ and $n=N-2$, every such ordering has a repeated difference.

**Proof.** All differences are nonzero because the entries are distinct. If the differences were also distinct, they would exhaust $G\setminus\lbrace0\rbrace$ except for a single element $d$.

The sum of the nonzero elements of $G$ is zero. Indeed, inversion $x\mapsto-x$ pairs them without fixed points, since a group of odd order has no element of order two. Thus the differences would sum to $-d\ne0$. But in a circular order each entry occurs once with either sign, so the sum telescopes to zero. This contradiction proves the theorem.

Since $N=n+2$ and $n>2$, the required nondivisibility holds. Already $\lbrace0,1,2\rbrace$ in $\mathbb Z/5\mathbb Z$ disproves the assertion. The zero-sum argument applies to directed differences. Sun's separate question in part (i) concerns distinct adjacent sums.

**Formal verification.** Lean proves the obstruction uniformly for finite abelian groups of odd order and uses the example modulo five to negate the conjecture. OpenAI Codex assisted with the counterexample and proof.

## Reference

Z.-W. Sun, [Some new problems in additive combinatorics](https://arxiv.org/pdf/1309.1679v9#page=9), *Nanjing University Journal of Mathematical Biquarterly* **36** (2019), 134–155, Conjecture 3.3(ii).
