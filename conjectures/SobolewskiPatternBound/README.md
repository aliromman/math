# Disproof of the pointwise bound in Sobolewski’s Conjecture 2 on monochromatic progressions in binary pattern sequences

**Abstract.** For the binary pattern consisting of a one followed by $j$ zeros, the first $2^j$ multiples of $2^{2j+4}-1$, starting with zero, all avoid the pattern. Sobolewski's proposed upper bound on the monochromatic length stays below 17. For $j=5$ this gives a progression of length 32 with step 16383.

## The bound and its constants

Color a nonnegative integer by the parity of the number of occurrences of a binary word $v$ in its expansion, counting overlaps and prefixing as many zeros as $v$ has leading zeros. Write $A_v(0,d)$ for the supremum of lengths of monochromatic progressions $0,d,2d,\ldots$. For words of length $m\ge2$ other than the all-zero word and the two-bit word $11$, Conjecture 2 of Sobolewski includes the assertion

$$
A_v(0,d)\le C_v d+B_v\qquad(d\ge2^{2m+1}).
$$

**Theorem.** For $v=10^j$ in word notation and $d=2^{2j+4}-1$, every $j\ge1$ satisfies

$$
A_v(0,d)\ge2^j,\qquad C_vd+B_v=17-2^{-j}-2^{-2j}.
$$

In particular, the assertion fails for every $j\ge5$.

**Computing the constants.** Here $m=j+1$ and the pattern has $j$ trailing zeros. The definition in Proposition 5.3 asks for the lexicographically first pair of $j$-bit words $x,y$ for which the total occurrence count in the three words

$$
x,\qquad yx,\qquad y0^j
$$

is odd. Juxtaposition means concatenation. The first word is too short. If $x$ is zero, the other words are identical. For the pair of numerical values $(1,0)$ neither contains the pattern. For $(1,1)$ the word $yx$ has two ones separated by only $j-1$ zeros, while $y0^j$ has one occurrence. Thus the first pair is $(1,1)$ and

$$
C_v=\frac{x}{2^{j+m-1}}=2^{-2j},\qquad B_v=y-2^j C_v=1-2^{-j}.
$$

This uses the defining parity test. The value zero for the second block in the remark after Proposition 5.6 would give a smaller intercept. Substitution of $d$ gives the stated expression, and $d\ge2^{2j+3}$ as required.

## A complemented block

Put $K=2j+4$. For $1\le n<2^j$, write

$$
nd=(n-1)2^K+\bigl(2^K-1-(n-1)\bigr).
$$

The low $K$ bits are the complement of the padded expansion of $n-1$. They start with $K-j$ ones. Their last $j$ bits cannot all be zero, since $n-1<2^j-1$. Hence the low block has no run of $j$ zeros. The high block has at most $j$ bits, too few for $v$, and the initial ones of the low block prevent any occurrence crossing the join. Zero itself also avoids $v$, proving the theorem.

The pattern varies with $j$. This argument leaves open the proposed sharp asymptotic intercept for each fixed pattern.

**Formal verification.** Lean checks the occurrence convention, minimal pair, step threshold and family estimate. It uses $j=5$ to refute the conjecture. OpenAI Codex assisted with the construction and formal proof.

## Reference

B. Sobolewski, [On monochromatic arithmetic progressions in binary words associated with pattern sequences](https://doi.org/10.1016/j.tcs.2024.114815), *Theoretical Computer Science* (2024), article 114815, Proposition 5.3 and Conjecture 2. The [preprint](https://arxiv.org/pdf/2204.05287v2#page=25) numbers the proposition 5.4.
