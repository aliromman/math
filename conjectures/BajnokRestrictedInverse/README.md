# Disproof of Bajnok’s Conjecture 7 on extremizers for restricted sumsets in finite abelian groups

**Abstract.** The eight nonzero squares modulo 17 have exactly 16 sums of three distinct elements. They attain the restricted sumset bound without forming an arithmetic progression. We show that this example and an eight-term interval account for every equality case of this size up to invertible affine maps.

## The inverse problem

For a finite subset $A$ of an abelian group, write $h^{\wedge}A$ for the set of sums of $h$ distinct elements of $A$. Suppose $|A|=m$, $2\le h\le m-2$, and the ambient group has finite order greater than one with least prime factor exceeding $h(m-h)+1$. Bajnok's Conjecture 7 asserts that

$$
|h^{\wedge}A|=h(m-h)+1
$$

holds precisely for arithmetic progressions and, when $(h,m)=(2,4)$, sets of the form $\lbrace a,a+x,a+y,a+x+y\rbrace$. For groups of prime order the lower bound follows from the Dias da Silva–Hamidoune theorem.

**Theorem.** Exactly 170 eight-element subsets of $\mathbb F_{17}$ have 16 restricted triple sums. They fall into two classes under $x\mapsto dx+t$ with $d\ne0$. There are 136 images of an interval and 34 images of

$$
Q=\lbrace1,2,4,8,9,13,15,16\rbrace.
$$

Since $3(8-3)+1=16<17$, the second class disproves the conjecture.

## Why the squares work

The multiplicative group $Q$ acts on triples of its elements. If a triple of distinct elements summed to zero, scaling by the inverse of one entry would give a triple containing 1. The other two would sum to 16, but the only unordered pairs in $Q$ with that sum are $(1,15)$ and $(8,8)$. Both force repetition. Conversely, $1+2+15\equiv1$ and $1+4+15\equiv3$. Scaling gives all squares and all nonsquares, respectively.

A progression of length eight would retain at least seven elements under a shift by its step. For $Q$, shifts by 1 and 3 retain three and four elements respectively, by inspection. Scaling again covers every nonzero step. This proves the disproof independently of the classification.

## Classification

Each extremizer has a unique missing sum $y$. Translation by $-y/3$ makes that sum zero. We can therefore enumerate sets avoiding zero and recover each original set by translation.

Here are the details of the small enumeration. Start with $B=\varnothing$ and $R=\mathbb F_{17}$, using representatives $0,\ldots,16$. Record $B$ when $|B|=8$, and discard a branch when $|B|+|R|<8$. Otherwise remove the least $x$ from $R$ and recurse twice.

1. Omit $x$ and keep $B$ and the remaining $R$.
2. Adjoin $x$ to $B$. Delete from the remaining $R$ every $u$ with $-x-u$ in the **old** $B$.

The deleted points are exactly those that would now complete a forbidden triple. By induction, every possible extension survives in precisely one branch. The output, grouped into dilations, is

$$
d\lbrace5,6,\ldots,12\rbrace\quad(1\le d\le8),
\qquad Q,\qquad 3Q.
$$

The interval has ordinary integer triple sums from 18 through 33 without gaps, since one can increase one entry at a time from $(5,6,7)$ to $(10,11,12)$ while keeping the entries strictly increasing. Thus all ten outputs miss exactly zero. Each has 17 translates with distinct missing sums, and normalization recovers the starting set. This gives the two asserted counts.

A second witness is $A=\lbrace0,1,3,4,5,9\rbrace$ modulo 11. Listing its twenty triples gives $\mathbb F_{11}\setminus\lbrace0\rbrace$, and each nonzero shift retains only three elements. Here $3(6-3)+1=10<11$. Xiao and Li studied the repeated-entry phenomenon for the squares modulo 17, and Zhang and Yang list the order-11 set and its sums. The inverse problem gives these calculations a common interpretation.

**Formal verification.** Lean checks the negation of Conjecture 7, both witnesses, completeness of the normalized enumeration, the affine classification and the orbit sizes. OpenAI Codex assisted with the connection to the conjecture, the classification and the formalization.

## References

1. B. Bajnok, [Open Problems About Sumsets in Finite Abelian Groups: Minimum Sizes and Critical Numbers](https://doi.org/10.1007/978-3-319-68032-3_2), *Combinatorial and Additive Number Theory II* (2017), 9–23, [Conjecture 7](https://arxiv.org/pdf/1512.03038v2#page=6).
2. J. A. Dias da Silva and Y. O. Hamidoune, Cyclic spaces for Grassmann derivatives and additive theory, *Bulletin of the London Mathematical Society* **26** (1994), 140–146.
3. W. Xiao and A. Li, [Counting certain quadratic partitions of zero modulo a prime number](https://doi.org/10.1515/math-2021-0032), *Open Mathematics* **19** (2021), Example 2.5 and Corollary 3.9.
4. Y. Zhang and Y. Yang, [The least non-partitionable zero-sum subset for zero-sum triples in finite abelian groups](https://arxiv.org/abs/2606.13764), 2026, Table 1.
