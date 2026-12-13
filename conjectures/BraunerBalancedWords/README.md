# Four-letter counterexamples to Brauner et al.’s Conjecture 4.1 on balanced words

**Abstract.** For every $k\ge2$ there is a balanced four-letter word of least period $4k$ that cannot be obtained by congruence substitutions from a balanced binary word. The periods are unbounded, so even up to translation there are infinitely many exceptions on a fixed alphabet.

## The word and the question

A two-sided word is a map from $\mathbb Z$ to a finite alphabet. It is balanced if, for each letter, its counts on any two intervals of equal length differ by at most one. A congruence substitution replaces one letter by new letters according to the indices of its successive occurrences. Each new letter occupies a single residue class of occurrence indices, and these classes partition $\mathbb Z$. An expansion allows finitely many such substitutions.

Brauner, Crama, Delaporte, Jost and Libralesso conjectured that each balanced word on $N$ letters either expands a balanced binary word or has a positive period at most $2^N-1$.

**Theorem.** For $k\ge2$, repeat in both directions the block

$$
\mathtt C(\mathtt{AB})^{k-1}\mathtt D(\mathtt{AB})^k.
$$

The resulting word is balanced, has least period $4k$ and admits no such expansion. The case $k=4$ already exceeds the four-letter bound 15. Distinct least periods rule out any finite list of exceptions up to translation.

## Balance by rotation

Set $p=4k$ and $a=2k-1$. At index $j$ assign a letter according to $r_j=ja\bmod p$. The intervals $[0,a)$ and $[a,2a)$ give A and B respectively. The two remaining residues $2a,2a+1$ give C and D. Starting at index 2 gives the displayed block. Indeed $r_2=2a$ and $r_{j+2}\equiv r_j-2\pmod p$. The even and odd positions therefore descend separately by two, alternating A and B until the next exceptional residue. In particular $r_{2+a}=2a+1$ since $a^2\equiv1\pmod p$.

An A at $j$ records a wrap from $r_{j-1}$ to $r_j$. Its indicator is

$$
\left\lfloor\frac{ja}{p}\right\rfloor-
\left\lfloor\frac{(j-1)a}{p}\right\rfloor.
$$

Telescoping on an interval of length $L$ gives either $\lfloor La/p\rfloor$ or $\lceil La/p\rceil$. The B indicator is the A indicator shifted by one. Multiplication by $a$ permutes residues, so C and D each occupy one congruence class modulo $p$. This proves balance. The single class occupied by C also forces every period to be a multiple of $p$.

## Recovering a putative binary ancestor

Under a sequence of congruence substitutions, a final letter occupies one arithmetic progression among occurrences of its original ancestor. Selecting terms of an arithmetic progression at a fixed stride $s$ again gives an arithmetic progression, whatever the phase.

Collapsing all descendants to their binary ancestors gives a word of period $p$. If one descendant occurs $m$ times per period and its ancestor $M$ times, a stride $s$ implies $sm=M$. Indeed, $s$ consecutive periods contain $sM$ consecutive ancestor occurrences, exactly $M$ of which select that descendant.

The counts of A, B, C, D are $a,a,1,1$. The ancestor containing A must have total divisible by $a$. Its common letters contribute a multiple of $a$ and its rare letters at most two. Since $a\ge3$, neither rare letter can belong to this ancestor. The same holds for B, so the only binary grouping is A with B and C with D.

Yet the $2k$ positions from C through D contain both rare letters, and the next $2k$ contain neither. This violates binary balance and proves the theorem.

## Scope

The density vector alone cannot distinguish the obstruction. Repeating $X^{2k-1}Y$ and alternating A and B on the X occurrences and C and D on the Y occurrences realizes the same frequencies by expansion. The four-letter density analysis in Theorem 5.4 of Brauner et al. thus addresses different information from the ordering required in Conjecture 4.1. Restivo and Rosone had already printed a different period-16 balanced example. The family here supplies unbounded periods.

**Formal verification.** Lean checks the spelling and interval counts, the divisibility obstruction for arbitrary finite expansions, the least periods and the failure of finiteness up to translation. Discovered using GPT-6.2 Astra.

## References

1. N. Brauner, Y. Crama, E. Delaporte, V. Jost and L. Libralesso, [Do balanced words have a short period?](https://doi.org/10.1016/j.tcs.2019.06.017), *Theoretical Computer Science* **793** (2019), 169–180, Definitions 2.7–2.8, Conjecture 4.1 and Theorem 5.4.
2. A. Restivo and G. Rosone, [On the product of balanced sequences](https://www.numdam.org/item/10.1051/ita/2011116.pdf), *RAIRO – Theoretical Informatics and Applications* **46** (2012), 131–145, especially p. 144.
