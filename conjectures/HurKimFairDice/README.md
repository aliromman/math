# Disproof of Hur and Kim’s fair dice conjecture (Conjecture 1)

**Abstract.** Three eight-sided dice are fair in every pairwise contest and admit no nontrivial move of either kind proposed by Hur and Kim. Their word cannot be reduced to the conjectured block form, even when successive blocks may use different permutations.

## The word problem

Partition the labels $1,\ldots,3n$ among three dice with $n$ equally likely faces each. Record the owner of each label in increasing order. The number of wins for $A$ over $B$ is the number of occurrences of a $B$ followed somewhere later by an $A$. A triple is fair if each die wins half the independent rolls against either opponent.

Hur and Kim [1] allow two moves. One exchanges disjoint adjacent pairs $xy$ and $yx$. The other interchanges a permutation of $ABC$ with an adjacent segment containing equal counts of all three letters. They conjectured that every fair word can be transformed into a concatenation of blocks $xyzzyx$ where $x,y,z$ are distinct.

## Counterexample

Consider the word

$$
\mathrm{AABCCCABBCCABBBBCAAAABCC}.
$$

The last column counts smaller labels on the next die in the cycle $A,B,C,A$, one count for each face.

| Die | Labels | Wins by face |
|---|---|---|
| A | 1, 2, 7, 12, 18, 19, 20, 21 | 0, 0, 1, 3, 7, 7, 7, 7 |
| B | 3, 8, 9, 13, 14, 15, 16, 22 | 0, 3, 3, 5, 5, 5, 5, 6 |
| C | 4, 5, 6, 10, 11, 17, 23, 24 | 2, 2, 2, 3, 3, 4, 8, 8 |

Each row totals 32 wins in 64 outcomes. No exchange can change this fair word, since the only unequal adjacent pairs are $AB,BC,CA$ and none occurs in reverse.

For a prefix of length $i$, let $D_i=(A_i-C_i,B_i-C_i)$, where the subscripts denote letter counts. A segment has equal counts precisely when its endpoints have the same $D$. A permutation of $ABC$ already has this property. To slide it past a nonempty balanced neighbor would therefore require a third occurrence of the same value.

| Three-letter block | Number of letters before the block | Prefix differences there | All prefix lengths with those differences |
|---|---:|---:|---|
| ABC | 1 | $(1,0)$ | 1, 4 |
| CAB | 5 | $(0,-1)$ | 5, 8 |
| CAB | 10 | $(-1,-1)$ | 10, 13 |
| BCA | 15 | $(-1,1)$ | 15, 18 |
| ABC | 20 | $(1,1)$ | 20, 23 |

These are all the permutations appearing as consecutive triples. None can slide. Every sequence of moves thus fixes the word. Its first two letters agree, whereas those of any proposed block differ.

**Formal verification.** Lean counts the wins, tests both moves at every pair of endpoints and proves isolation under any finite sequence. It excludes both arbitrary block concatenations and repetitions of one fixed block. Discovered using GPT-6.2 Astra.

## Reference

1. I. Hur and Y. Kim. [Possible probability and irreducibility of balanced nontransitive dice](https://doi.org/10.1155/2021/6648248). *Journal of Mathematics* (2021), article 6648248, Conjecture 1. In the [preprint](https://arxiv.org/abs/2006.12866) this is Conjecture 3.5.
