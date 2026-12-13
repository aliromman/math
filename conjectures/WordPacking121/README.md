# Proof of the Burstein–Hästö–Mansour conjecture on the packing density of the vincular pattern 12-1

**Abstract.** The maximum number of copies of $12\!-\!1$ in an $n$-letter word is $\lfloor n(n-1)/6\rfloor$ on every ordered alphabet of size at least two. The binary construction of Burstein and Mansour is therefore optimal even when more letters are available. A count by increasing runs proves the bound.

## The adjacent rise

An occurrence uses positions $i,i+1,j$ with $j>i+1$ and $w_i=w_j<w_{i+1}$. For example, $121211$ has three copies starting at the first position and two at the third. Let $M(k,n)$ be the maximum count over words of length $n$ on $k$ ordered letters.

**Theorem.** For $k\ge2$ and $n\ge0$,

$$
M(k,n)=\left\lfloor\frac{n(n-1)}6\right\rfloor.
$$

There are $\binom{n-1}{2}$ possible triples for $n\ge3$. The quotient by this denominator tends to $1/3$ in both orders of taking $k,n\to\infty$, proving the density conjecture in §3.2 of Burstein, Hästö and Mansour. Indeed the maximum stabilizes already at $k=2$, and the one-letter count is zero.

## Proof

Cut between $w_i$ and $w_{i+1}$ whenever $w_i\ge w_{i+1}$. This partitions the word into maximal strictly increasing runs. Write $d$ for the number of runs of length at least two, $s$ for the number of singletons, and $e$ for the total number of letters beyond the first two in the longer runs. Thus $n=2d+s+e$.

Each copy starts in a long run. Its last letter must belong to a later run, since the starting letter cannot recur in the first run. A later singleton can complete at most one copy per earlier long run. For a pair of long runs, if the earlier has length $a$, at most $a-1$ copies can start there and finish in the second. Each possible starting letter occurs at most once in the later run.

Count one copy per pair of long runs and charge the remaining allowance $a-2$ to the extra letters of the first run. Each extra letter receives at most $d$ charges. The count is bounded by

$$
F_n(d)=\binom d2+d(s+e)=\binom d2+d(n-2d).
$$

The binary word $(12)^d1^{n-2d}$ attains this bound. Each initial 1 of a pair contributes one copy for each later pair and each trailing singleton. Finally,

$$
n(n-1)-6F_n(d)=(n-3d)(n-3d-1).
$$

This product of consecutive integers is nonnegative. At $d=\lfloor n/3\rfloor$ it is zero or two, proving the formula.

**Formal verification.** Lean proves the finite maximum and both density limits. Burstein and Mansour proposed the finite optimum. OpenAI Codex assisted with the all-alphabet upper bound and the formalization.

## References

1. A. Burstein and T. Mansour, [Conference version of the pattern-packing problem](https://citeseerx.ist.psu.edu/document?doi=5f392d5108197f3b3fe013bb083985c9c350e79b&repid=rep1&type=pdf), 2003, Proposition 4.7.
2. A. Burstein, P. Hästö and T. Mansour, [Packing patterns into words](https://doi.org/10.37236/1692), *Electronic Journal of Combinatorics* **9** (2003), R20, §3.2, following Proposition 3.7.
