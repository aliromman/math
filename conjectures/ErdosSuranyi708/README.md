# Proof of Erdős Problem 708

Let $A$ be a set of $n\ge 1$ positive integers and let $M=\max A$. Every run of $M$ consecutive integers contains a set $B$ with

$$
|B|\le 2n,\qquad \prod_{a\in A}a\mid\prod_{b\in B}b.
$$

Thus $g(n)\le 2n$ for every $n\ge 1$. For every $\varepsilon>0$ and all large $n$, the 1959 construction gives an input of size $n$ on which every valid selection has more than $(2-\varepsilon)n$ elements. The least universal budget therefore satisfies $g(n)=(2+o(1))n$. The same upper bound implies the 1992 question $g(n)<(2+\varepsilon)n$ for every $\varepsilon>0$ and every large $n$. [Erdős and Surányi, 1959, §9](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [Erdős, 1992, pp. 34–35](https://hrj.episciences.org/125/pdf) · [Problem 708](https://www.erdosproblems.com/708)

## Why two selections suffice

Match each input to a prime. One side of the matching fixes distinct interval positions that carry all but at most one prime power of each matched input, and each omitted prime power needs at most one repair. Every remaining prime has its own witness input.

A weighted count of prime powers then compares the target interval with $\{1,\ldots,M\}$. The comparison leaves enough spare value to turn a fractional selection into distinct positions. Two copies of each witness, matched to multiples of its cofactor and allowed one shared extra position, cost half a unit. The resulting count is an integer strictly less than $2n+1$, hence at most $2n$. [Argument](Argument.md) · [Sieve estimate](PointwiseSieve.md)

## A three-number example

Erdős and Surányi used the inputs $77=7\cdot 11$, $91=7\cdot 13$, and $143=11\cdot 13$ with the run from 5935 through 6077. Its only multiple of any pair of the three primes is $6006=6\cdot 7\cdot 11\cdot 13$, and it contains no multiple of $13^2$. Three selections cannot supply two copies of each prime. Four suffice, for example $5950,5951,5954,6006$. [Original example, §1](https://www.renyi.hu/~p_erdos/1959-07.pdf)

## Statement

The function $g(n)$ is the least budget that works for every input of size $n$ and every integer interval. An instance may use fewer selections: the inputs $2,\ldots,n+1$ occupy an interval of length only $n+1$. The 1992 formulation asks for inputs at least 2 and for a window of $\max A$ consecutive integers starting at a nonnegative shift. The exact Lean theorem also allows the input 1, as in the 1959 problem, and an arbitrary integer starting point. A window containing zero is covered by its singleton. The 1992 strict inequality on nonnegative shifts, and the limit $g(n)/n\to 2$, are derived from the exact bound and the 1959 examples. [Statement](Statement.lean) · [Upper bound](Proof.lean) · [Lower bound](HistoricalLower.lean) · [Limit](Limit.lean)

## The finite part of the sieve

The sieve is inductive except for the last cofactor, where the cutoff prime $y$ satisfies $L/3<y\le L$. That case is a comparison of prime counts.

- Every cutoff with $L<2000$ is decided directly.
- For $2000\le L<9{,}000{,}000$ a finite grid of lengths and cutoff rectangles is checked in the kernel. The certificate uses 197,614 endpoints and 2,529 ranges. Above 1201 it counts integers coprime to the primorial through 1201, which includes every larger prime.
- For $L\ge 9{,}000{,}000$ a Chebyshev kernel of modulus 180 supplies the bound. Its constant meets the supporting line for the geometric weights at this threshold.

The finite range is the part of the last-cofactor estimate that the explicit kernel constant does not reach. It is not a search over input sets. [Sieve note](PointwiseSieve.md) · [Grid](Pointwise/MediumSamples.lean) · [Large range](Pointwise/LargeEndpoint.lean)

## Verification

From a clean checkout of this branch, run the verifier at the repository root.

```sh
python3 scripts/verify.py --base bfb4279cef94bf3359b4b5fe69507d11eab92a5d --fetch-cache
```

The pins are Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The verifier builds the modules, replays the proofs in the kernel, and checks the transitive axioms. The final theorems use only `propext`, `Classical.choice`, and `Quot.sound`. [Axiom contract](axioms)

## Prior work

- **Erdős and Surányi** published the selection problem in 1959 and credited Tibor Gallai with posing it in 1948. Their §9 construction shows that more than $(2-\varepsilon)n$ selections can be necessary; that argument is formalized here. In 1992 Erdős separated the asymptotic question $g(n)<(2+\varepsilon)n$ from the stronger question $g(n)\le 2n$. [1959 paper](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [1992 restatement](https://hrj.episciences.org/125/pdf)
- **Haoyu Chen** proved a $2n$ bound when the maximum input has cubic height, and a formal $12n$ bound for every $n$. The finite linear separation and rounding lemmas adapt Chen’s CC0 Lean code. [Paper](https://doi.org/10.5281/zenodo.22660853) · [Exact source revision](https://github.com/chy4pro/erdos-708-explicit-upper-bounds/tree/dc150fd723184cc4e6f367aac6e7a8c9c7890f34)
- **Ziming Wang** combined a transfer theorem with Chen’s atom inequality to obtain $10n$ and the coefficient $56501/6400$, and proved $2n$ for $M\ge 16n^2$. **C. Bergström** used whole-cofactor peeling, rank rounding, and weighted valuations to obtain $(56501/6400+o(1))n$. A second preprint studied telescoping and restricted prime weights. [Wang’s manuscript](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/main/papers/main-paper/main.tex) · [Bergström’s linear bound](https://doi.org/10.5281/zenodo.24342718) · [Bergström’s telescoping estimates](https://doi.org/10.5281/zenodo.24366998)
- Later notes give exact values for small sets and extend the $2n$ bound in several height ranges. A preprint of 27 November 2026 obtains it for large $n$ when $M\le 2.0001n$ or $M\ge(n+3)^2$, among other partial results. [Finite cases $n=4,5$](https://hexagonmath.org/pdf/2611.00694v1) · [The case $n=7$](https://aixiv.science/abs/aixiv.261126.000004) · [November 27 preprint](https://aixiv.science/abs/aixiv.261127.000002)
- We checked the original papers, the problem repositories, and the recent preprints, and found no earlier proof of $g(n)\le 2n$ for unrestricted inputs. Discovered using GPT-6.2 Astra. The lower bound is Erdős and Surányi’s, and the finite separation lemmas adapt Chen’s formalization. An independent AI researcher audited the mathematics and its translation. [Erdős Problems catalogue](https://github.com/teorth/erdosproblems) · [Plasma research record](https://github.com/plasma-ai/erdos/tree/main/wiki/problems/integer_sequences/E0708) · [Formal Conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/4388)
