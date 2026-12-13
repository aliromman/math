# Proof of Borg’s Conjecture 1.4 on intersecting systems of signed sets

**Abstract.** In a family of partially labelled sets, two members intersect if they agree somewhere on their common domain. We prove that a largest intersecting family can always be obtained by prescribing one label at one coordinate. A largest family without a common labelled coordinate exists exactly when the labels are binary and three coordinates of maximum weighted degree occur in exactly the same supports.

## The problem

Let $\mathcal F$ be a nonempty family of nonempty subsets of a finite set $V$. A signed set is a word $b:B\to\mathbb Z/k\mathbb Z$ on a support $B\in\mathcal F$, where $k\ge2$. An intersecting family $\mathcal A$ contains only pairs of words that agree at some common coordinate. A **star** consists of all words taking a prescribed value at a prescribed coordinate $i$. Its size is

$$
D_i=\sum_{B\in\mathcal F,\ i\in B} k^{|B|-1}.
$$

**Theorem (Borg [1], Conjecture 1.4).** Put $M=\max_{i\in V}D_i$. Every intersecting family has size at most $M$. A family of size $M$ that is not a star exists if and only if $k=2$ and there are three distinct coordinates of degree $M$ such that every support contains all three or none.

Borg proved special cases including families compressed toward one coordinate [1]. The size bound also follows by combining his reduction to decreasing weights on a hereditary family [2] with the weighted inequality of Chang, Liu and Liu [3]. We give a direct argument. Its main feature is that equality forces the entire choice of words to depend on coordinates that always occur together.

## One representative per orbit

Complete the words of $\mathcal A$ in every possible way to words on $V$. Any two completions still agree somewhere. Adding the same nonzero element to every coordinate changes every letter, so each orbit of these global shifts contains at most one completion. Choose one representative from every orbit, keeping all the completions. Call the resulting set $U$. Only its representative property will be needed.

On the uniform space of full words put $h=k\mathbf1_U-1$. Then $\mathbb E h=0$ and $\mathbb E h^2=k-1$. Let $h_B$ be the average of $h$ with the letters on $B$ fixed. Each selected word on $B$ forces $h_B=k-1$. Each of its other $k-1$ shifts forces $h_B=-1$, since shifting any extension back gives a completion already in $U$. The shift orbits of selected words on $B$ are disjoint. Writing $\mathcal A_B$ for these words, we get

$$
k(k-1)|\mathcal A_B|\le k^{|B|}\mathbb E h_B^2.
\tag{1}
$$

To add these inequalities without counting the same variation many times, let $P_i$ average over coordinate $i$. Expand the product of the identities $P_i+(1-P_i)$ applied to $h$. The term $u_S$ using $1-P_i$ exactly on $S$ depends only on $S$ and averages to zero in each of its coordinates. Distinct terms are orthogonal by averaging over a coordinate in their symmetric difference. Thus

$$
h_B=\sum_{S\subseteq B}u_S,\qquad
m_S=\frac{\mathbb E u_S^2}{k-1},\qquad
m_\varnothing=0,\qquad\sum_S m_S=1.
$$

By (1),

$$
|\mathcal A|\le \sum_{S\ne\varnothing}m_S
\sum_{B\in\mathcal F,\ S\subseteq B} k^{|B|-1}\le M.
$$

Indeed the inner sum is at most $D_i$ for any $i\in S$. A star of degree $M$ attains the bound.

## Equality forces a single class of coordinates

Suppose $|\mathcal A|=M$. For each $S$ with $m_S>0$ the inner sum must equal $D_i=M$ for every $i\in S$. All summands are positive. Hence every support containing any member of $S$ contains all of $S$.

Group coordinates into classes according to the supports containing them. Grouping the $u_S$ accordingly expresses $h$ as a sum of functions on disjoint classes. If two summands were nonconstant, varying those classes independently from their minimum to their maximum would give at least three distinct values. But $h$ has only two. Thus $U$ depends on a single class $C$ of degree $M$.

Let $D$ be the accepted patterns on $C$. Its density is $1/k$. On a support disjoint from $C$ we have $h_B=0$, so (1) excludes any selected word. On a support containing $C$, every selected word restricts to $D$, and all such extensions together have size $M$ across the supports. Equality therefore selects all of them. In particular $D$ is intersecting, since two patterns disagreeing everywhere could be extended to disagree everywhere on any support containing $C$.

## Rigidity on a full support

Here is the full-word argument underlying the theorem of Berge and Livingston discussed in [1, Theorem 1.1]. Arrange $k$ words in rows so each column is a permutation of the alphabet. Exactly one row lies in $D$. Indeed, at most one can, and a uniformly random such array has expected count $k/k=1$.

Start with a pattern in $D$ and change one letter at a time until reaching a nonzero global shift of it, which lies outside $D$. At the first exit, write $x$ for the last pattern in $D$ and $a\to b$ for the change at coordinate $i$. Choose any other letters off $i$ that differ everywhere from those of $x$. The word with these letters and value $b$ at $i$ disagrees everywhere with $x$. Include both as rows of an array, filling each column independently. Swap their entries at $i$. The first row has left $D$, so the second must enter. We have reproduced the same boundary at the new letters off $i$.

For $k\ge3$, any two assignments off $i$ have an intermediate assignment differing everywhere from both. Two applications of the swap therefore give every word with value $a$ at $i$. This is a full star by cardinality. For $|C|\le2$ there is at most one coordinate off $i$, so at most one swap suffices even for $k=2$. In both cases the description of $\mathcal A$ by all extensions of $D$ makes $\mathcal A$ a star.

Finally suppose $k=2$ and three distinct coordinates of maximum degree belong to exactly the same supports. Select the words having at least two zeros on those three coordinates. Any two such words share a zero. Exactly four of the eight patterns qualify, giving size $M$. No coordinate has a fixed label throughout the family, so this maximum is not a star.

## Formal verification

Lean proves the existence of a maximizing star and both directions of the exceptional-case criterion, including the full-support argument. Discovered using GPT-6.2 Astra.

## References

1. P. Borg. [Intersecting systems of signed sets](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r41). *Electronic Journal of Combinatorics* **14** (2007), R41.
2. P. Borg. [On Chvátal’s conjecture and a conjecture on families of signed sets](https://staff.um.edu.mt/peter.borg/publications/conjectures%20gen.pdf). Manuscript (2010), Theorem 4.2 and Lemma 4.3.
3. F. Chang, H. Liu and M. Liu. [A proof of Chvátal’s conjecture via a sharp correlation inequality](https://arxiv.org/abs/2609.19123). arXiv:2609.19123 (2026), Proposition 5.3.
