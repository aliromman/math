# Proof of Erdős Problem 708

Let $A$ be a set of $n\ge 1$ positive integers and let $M=\max A$. Every run of $M$ consecutive integers contains a set $B$ with

$$
|B|\le 2n,\qquad \prod_{a\in A}a\mid\prod_{b\in B}b.
$$

Thus $g(n)\le 2n$ for every $n\ge 1$. For every $\varepsilon>0$ and all large $n$, the 1959 construction gives an input of size $n$ on which every valid selection has more than $(2-\varepsilon)n$ elements. The least universal budget therefore satisfies $g(n)=(2+o(1))n$. The same upper bound implies the 1992 question $g(n)<(2+\varepsilon)n$ for every $\varepsilon>0$ and every large $n$. [Erdős and Surányi, 1959, §9](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [Erdős, 1992, pp. 34–35](https://hrj.episciences.org/125/pdf) · [Problem 708](https://www.erdosproblems.com/708)

The argument is written out in [Argument.md](Argument.md). A matching fixes distinct positions that carry all but at most one prime power of each matched input, and each omitted prime power needs at most one repair. A fair-coin weighting compares the target interval with $\{1,\ldots,M\}$. The comparison leaves enough spare value that a fractional selection rounds to an integer strictly less than $2n+1$.

## A three-number example

Erdős and Surányi used the inputs $77=7\cdot 11$, $91=7\cdot 13$, and $143=11\cdot 13$ with the run from 5935 through 6077. Its only multiple of any pair of the three primes is $6006=6\cdot 7\cdot 11\cdot 13$, and it contains no multiple of $13^2$. Three selections cannot supply two copies of each prime. Four suffice, for example $5950,5951,5954,6006$. [Original example, §1](https://www.renyi.hu/~p_erdos/1959-07.pdf)

## Statement

The function $g(n)$ is the least budget that works for every input of size $n$ and every integer interval. An instance may use fewer selections: the inputs $2,\ldots,n+1$ occupy an interval of length only $n+1$. The 1992 formulation asks for inputs at least 2 and for a window of $\max A$ consecutive integers starting at a nonnegative shift. The exact theorem also allows the input 1 and an arbitrary integer starting point. A window containing zero is covered by its singleton. [Statement](Statement.lean) · [Upper bound](Proof.lean) · [Lower bound](HistoricalLower.lean) · [Limit](Limit.lean)

## The interval comparison

The last step of the weighting is an interval of length $L$ whose nonsmooth part, above a prime $y$ with $L/3<y\le L$, consists of primes and twice-primes. Every interval of length $L$ has 2-adic weight at least the weight of $1,\ldots,L-1$. For $L<9216$ that comparison is one inequality at the cutoff $\max(2,\lfloor L/3\rfloor)$, with odd exponents capped at 3, or at 2 when $L=7$. From $9216$ the same comparison is read from $\log(L!)$, and from $9{,}000{,}000$ from a Chebyshev bound on the sum of reciprocal primes. [Short intervals](Pointwise/ShortEndpoint.lean) · [Middle intervals](Pointwise/MiddleEndpoint.lean) · [Large intervals](Pointwise/LargeEndpoint.lean)

## Verification

From a clean checkout of this branch, run the verifier at the repository root.

```sh
python3 scripts/verify.py --base bfb4279cef94bf3359b4b5fe69507d11eab92a5d --fetch-cache
```

The pins are Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The verifier builds the modules, replays the proofs in the kernel, and checks the transitive axioms. The final theorems use only `propext`, `Classical.choice`, and `Quot.sound`. [Axiom contract](axioms)

## Prior work

Erdős and Surányi published the selection problem in 1959 and credited Tibor Gallai with posing it in 1948. Their §9 construction, formalized here, shows that more than $(2-\varepsilon)n$ selections can be necessary. In 1992 Erdős separated $g(n)<(2+\varepsilon)n$ from the stronger question $g(n)\le 2n$. Chen proved $2n$ when the maximum input has cubic height, and a formal $12n$ bound for every $n$; the finite separation and rounding lemmas adapt his Lean code. Wang obtained $10n$ and the coefficient $56501/6400$, and proved $2n$ for $M\ge 16n^2$. Bergström obtained $(56501/6400+o(1))n$. Later notes give exact values for small sets and extend the $2n$ bound in several height ranges. The original papers, the problem repositories, and the recent preprints contain no earlier proof of $g(n)\le 2n$ for unrestricted inputs. Discovered using GPT-6.2 Astra. The lower bound is Erdős and Surányi’s, and the finite separation lemmas adapt Chen’s formalization. [1959 paper](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [1992 restatement](https://hrj.episciences.org/125/pdf) · [Chen](https://doi.org/10.5281/zenodo.22660853) · [Chen’s source revision](https://github.com/chy4pro/erdos-708-explicit-upper-bounds/tree/dc150fd723184cc4e6f367aac6e7a8c9c7890f34) · [Wang](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/main/papers/main-paper/main.tex) · [Bergström’s linear bound](https://doi.org/10.5281/zenodo.24342718) · [Bergström’s telescoping estimates](https://doi.org/10.5281/zenodo.24366998) · [Finite cases $n=4,5$](https://hexagonmath.org/pdf/2611.00694v1) · [The case $n=7$](https://aixiv.science/abs/aixiv.261126.000004) · [November 27 preprint](https://aixiv.science/abs/aixiv.261127.000002) · [Erdős Problems catalogue](https://github.com/teorth/erdosproblems) · [Plasma research record](https://github.com/plasma-ai/erdos/tree/main/wiki/problems/integer_sequences/E0708) · [Formal Conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/4388)
