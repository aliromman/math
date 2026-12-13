# Proof of Bevan and Threlfall’s Conjecture 21 on consecutive patterns between inversion thresholds

**Abstract.** A fixed consecutive pattern occurs with probability tending to one throughout the interval between its two inversion thresholds. We prove a finite avoidance bound by testing disjoint blocks of a weighted random permutation. Untested inversion digits contain an independent copy of the tested sum, which keeps the cost of conditioning on an exact inversion count bounded.

## The two thresholds

Choose a permutation of $n$ letters uniformly among those with $m$ inversions, where an inversion is a pair of positions in decreasing value order. Write $N=\binom n2$. A consecutive copy of a permutation $\pi$ of length $k$ is a block of $k$ adjacent entries with the relative order of $\pi$. Let $s$ be the number of inversions of $\pi$ and $s'=\binom k2-s$.

**Theorem.** Suppose $0\le m=m(n)\le N$ eventually. The probability of a consecutive copy tends to one provided

$$
\frac{m}{n^{1-1/s}}\to\infty,\qquad
\frac{N-m}{n^{1-1/s'}}\to\infty,
$$

omitting each condition whose inversion parameter is zero. For example $2143$ requires $m/\sqrt n\to\infty$ and $(N-m)/n^{3/4}\to\infty$.

Bevan and Threlfall established the thresholds near the two endpoints. Their Conjecture 21 asks for the full intervening range. For $n\ge3$, $k\ge1$ and $0\le m\le N/2$ we prove

$$
\Pr(\text{avoid }\pi\mid m)
\le52\left(1-\frac{1}{k!}\left(\frac{m}{m+n}\right)^s\right)^{\lfloor n/(4k)\rfloor}. \tag{1}
$$

A zeroth power has value one throughout.

## Making the required layer a mode

Weight a permutation with $h$ inversions by $q^h$, $0<q\le1$. Its inversion digits count smaller entries to the right. These digits range independently over $0,\ldots,j-1$ for $j=n,n-1,\ldots,1$, since each digit specifies the rank among remaining letters. Their sum is $h$, and the weight factors over digits.

Write $A_h$ for the unweighted layer sizes. Their generating polynomial is $\prod_{j=1}^n(1+x+\cdots+x^{j-1})$, so the sequence is symmetric and log-concave. Here we use closure under convolution of log-concave sequences with interval support. Indeed, their Toeplitz matrices $(a_{j-i})$ have nonnegative minors of order two by decreasing successive ratios. Matrix multiplication represents convolution and preserves this property by Cauchy–Binet.

For $m>0$ choose $q=A_{m-1}/A_m\le1$. The layers $m-1,m$ tie at the maximum under this weight. For $m=0$ take $q>0$ sufficiently small to make zero modal. In both cases $q\ge m/(m+n)$. To see this for positive $m$, decrease a positive digit by one and weight the move by its old value. Each starting code contributes $m$, whereas a destination code receives at most the sum of its digits plus $n$. Hence $m A_m\le(m-1+n)A_{m-1}$.

## Testing blocks and recovering the exact count

Put $a=\lfloor n/4\rfloor$. Test disjoint complete blocks of $k$ positions in the consecutive slice of digits having $a+1,\ldots,2a$ possible values. Comparisons within a block depend only on its digits, since they successively select ranks from an ordered list. Under the weighted law, fix the sets of values assigned to the blocks and the remaining positions. Inversions across blocks are fixed, so block orders are independent, and each block has probability at least $q^s/k!$ of matching $\pi$. Thus failure on all test blocks has probability at most $(1-q^s/k!)^{\lfloor a/k\rfloor}$.

Let $X$ be the sum of the slice digits and $Y$ that of the others. For each digit of width $j$ in the slice there is a distinct untouched digit of width $2j$, since $2a<2j\le4a\le n$. The identity

$$
1+x+\cdots+x^{2j-1}=(1+x+\cdots+x^{j-1})(1+x^j)
$$

at the level of generating polynomials shows that $Y$ has the law of an independent copy of $X$ plus independent noise, also after tilting. Thus the largest atom $P$ of $Y$ is no larger than the largest atom of $X$.

Each of the two independent sums has a log-concave law. With $L=\lceil2/P\rceil$, each places at least half its mass within distance $L$ of a mode. Indeed, on either side the atom at distance $L$ is at most half the peak by monotonicity and normalization. Log-concavity then bounds every farther atom by half the atom $L$ steps closer. Summing on the two disjoint tails proves the assertion.

Consequently $X+Y$ places at least $1/4$ of its mass in $4L+1$ consecutive integers. Since $(4L+1)P\le13$, the modal atom at $m$ has probability at least $P/52$. For any event $E$ determined by the slice, independence gives

$$
\Pr(E,\ X+Y=m)\le P\Pr(E).
$$

Conditioning on $m$ thus costs at most a factor of 52 and restores the uniform law on that layer. Applying this to failure on the test blocks proves (1).

## Passage to the limit

For $s>0$, $n(m/(m+n))^s$ diverges under the lower threshold condition. Indeed it is at least $n/2^s$ for $m\ge n$, and at least $(m/n^{1-1/s})^s/2^s$ otherwise. For $s=0$ it equals $n$. Thus (1) tends to zero on the lower half. Replacing every value $x$ by $n+1-x$ exchanges $m$ with $N-m$ and $s$ with $s'$, proving the upper half even for sequences alternating between the two ranges. The empty pattern always occurs.

**Formal verification.** Lean checks the finite bound and the two-threshold limit. Discovered using GPT-6.2 Astra.

## References

1. D. Bevan and D. Threlfall, [Thresholds for Patterns in Random Permutations with a Given Number of Inversions](https://doi.org/10.37236/12601), *Electronic Journal of Combinatorics* **31** (2024), P4.6, Theorem 1 and Conjecture 21.
2. H. Crane, S. DeSalvo and S. Elizalde, [The probability of avoiding consecutive patterns in the Mallows distribution](https://arxiv.org/abs/1609.01370), 2016.
