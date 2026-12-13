# Proof of Černý’s Conjecture 34 on counting fair words

**Abstract.** For fixed length $n$, the number of fair words is a monic polynomial in the alphabet size of degree $\lceil n/2\rceil$. Palindromes supply the leading term. The key observation is that a fair word in which no letter occurs more than twice must itself be a palindrome.

## Fairness and the counting polynomial

A scattered pair $ab$ in a word $w$ is a pair of positions $i<j$ with $w_i=a$ and $w_j=b$. A word is **fair** if the numbers of scattered pairs $ab$ and $ba$ agree for every pair of distinct letters. Let $F(k,n)$ count such words of length $n$ on a fixed alphabet of $k$ letters, allowing unused letters.

**Theorem (Černý's Conjecture 34).** For every $n\ge1$, put $d=\lceil n/2\rceil$. There is a polynomial $p_n\in\mathbb Z[X]$ with $p_n(1)=0$, either zero or of degree at most $d-2$, such that for all $k\ge1$,

$$
F(k,n)=k\bigl(k^{d-1}+p_n(k)\bigr).
$$

## When the number of distinct letters is largest

Write $c_a$ for the multiplicity of a letter that occurs. As Černý observed, $c_ac_b$ is even for distinct $a,b$, since it counts the two equally numerous types of pair. At most one multiplicity is odd. Consequently

$$
\sum_a\left\lceil c_a/2\right\rceil=d.
$$

In particular, the word uses at most $d$ letters and equality requires every multiplicity to be at most two.

Suppose all multiplicities are at most two. If the first letter $a$ and last letter $b$ differed, deleting all other letters would leave one of

$$
ab,\quad aab,\quad abb,\quad aabb,\quad abab.
$$

Each has more $ab$ pairs than $ba$ pairs. Hence the endpoints agree. Deleting both preserves fairness, since each occurrence of another letter loses one pair of each orientation with the endpoint letter. Repeating proves that the word is a palindrome.

## Counting by equality of positions

Conversely every palindrome is fair, since reversal exchanges the two orientations. The first $d$ positions determine it freely, contributing $k^d$ words.

Partition the positions of each remaining fair word by equality of letters. Fairness and failure of palindromicity depend only on this partition. Each such partition with $r$ classes contributes

$$
k(k-1)\cdots(k-r+1)
$$

labelings, also when $k<r$, in which case the product vanishes. We have $2\le r<d$ because constant words are palindromes and the case of $d$ letters was settled above. Removing the common factor $k$ leaves integer polynomials of degree at most $d-2$, each vanishing at 1. Their sum is the required $p_n$.

**Formal verification.** Lean checks the palindrome criterion, the expansion in falling factorials and all the polynomial conditions. OpenAI Codex assisted with the argument and formalization.

## Reference

A. Černý, [On Fair Words](https://doi.org/10.25596/JALC-2009-163), *Journal of Automata, Languages and Combinatorics* **14** (2009), 163–174, Conjecture 34.
