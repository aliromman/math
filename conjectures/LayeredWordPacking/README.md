# Disproof of the finite layered-maximizer assertion in Burstein, Hästö and Mansour’s Conjecture 2.8

**Abstract.** Three layered patterns of length five admit no layered maximizer among nine-letter words on four letters. A word scoring 61 beats the layered optimum by one. This refutes the finite assertion in Conjecture 2.8 of Burstein, Hästö and Mansour and its restatement as Barton's Conjecture 5.

## Layered words

A word is layered if each layer is weakly decreasing and every letter in a layer is smaller than every letter in subsequent layers. The strict rises separate the layers. A subsequence has a given pattern if all comparisons of letters, including equalities, agree. Its occurrence is counted by the positions chosen.

Given a set of layered patterns of a common length, the finite conjecture asks whether some layered word maximizes the total occurrence count for each positive alphabet size and word length. Barton proved the separate equality of iterated density limits.

**Counterexample.** On $1<2<3<4$, take the three patterns

$$
111\mid2\mid3,\qquad 1\mid3222,\qquad 11\mid322,
$$

where bars indicate layers. The word $111342222$ has a single copy of $11123$, using its first five letters. For each remaining pattern the largest selected letter may be 3 or 4, and the terminal letters must be twos. The total is

$$
1+3\cdot2\binom43+\binom32\cdot2\binom42=61.
$$

## The exact layered bound

Every letter of a layered word occurs in a single block. Cut the ordered alphabet at any of its three gaps and reverse the order within each resulting part. Then replace letter $x$ by $m_x$ copies, where $m_x\ge0$ and $\sum_xm_x=9$. This generates all layered words, since unused letters can be assigned zero multiplicity.

For reproducibility, let $x\prec y$ mean that the block of $x$ precedes the block of $y$. For each $x<y<z$ add the following contributions.

* When $x\prec y\prec z$, add $\binom{m_x}3m_y m_z$.
* When $x\prec z\prec y$, add $m_xm_z\binom{m_y}3+\binom{m_x}2m_z\binom{m_y}2$.

These are all possible assignments of the three distinct letters. Maximizing the sum over the $\binom{12}{3}=220$ weak compositions in each block order gives

| Block order | Maximum |
| --- | ---: |
| $4321$ | 0 |
| $1\mid432$ | 60 |
| $21\mid43$ | 60 |
| $1\mid2\mid43$ | 60 |
| $321\mid4$ | 0 |
| $1\mid32\mid4$ | 60 |
| $21\mid3\mid4$ | 40 |
| $1\mid2\mid3\mid4$ | 60 |

For instance $113322222$ scores $2\cdot2\binom53+2\binom52=60$. Thus no layered word can maximize the unrestricted score.

**Formal verification.** Lean independently generates layered words by prepending letters, proves coverage, counts the subsequences and refutes both formulations. OpenAI Codex assisted with the examples and formal proof.

## References

1. A. Burstein, P. Hästö and T. Mansour, [Packing patterns into words](https://doi.org/10.37236/1692), *Electronic Journal of Combinatorics* **9** (2003), R20, Conjecture 2.8.
2. R. W. Barton, [Packing densities of patterns](https://doi.org/10.37236/1833), *Electronic Journal of Combinatorics* **11** (2004), R80, §3, Conjecture 5.
