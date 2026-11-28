# Two selections per input in Erdős–Surányi Problem 708

Let $A$ be a set of $n\ge1$ positive integers and let $M=\max A$. Every run of $M$ consecutive integers contains a set $B$ with

$$
|B|\le 2n,\qquad \prod_{a\in A}a\mid\prod_{b\in B}b.
$$

This proves $g(n)\le 2n$ for every $n\ge1$. Erdős and Surányi constructed examples that require $(2-o(1))n$ selections. Together the results determine the best universal coefficient. [Erdős and Surányi, 1959, §9](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [Erdős, 1992, pp. 34–35](https://hrj.episciences.org/125/pdf) · [Problem 708](https://www.erdosproblems.com/708)

## Why two selections suffice

First match inputs to primes. One part of the matching fixes distinct interval positions that carry all but one prime power of their respective inputs. Each omitted prime power needs at most one repair. In the other part, every remaining prime has its own witness input.

A weighted count of prime powers then compares the translated interval with $1,\ldots,M$. The comparison leaves enough extra value to turn fractional selections into a set of distinct positions. The saving comes from matching two copies of each witness to multiples of its cofactor, with one additional common position. This costs half a unit in the estimate. Integrality gives the exact bound. [Mathematical proof](PointwiseArgument.md) · [Sieve estimate](PointwiseSieve.md)

## A three-number example

Erdős and Surányi used the inputs $77=7\cdot11$, $91=7\cdot13$, and $143=11\cdot13$ with the run from 5935 through 6077. Its only multiple of any pair of the three primes is $6006=6\cdot7\cdot11\cdot13$, and it contains no multiple of $13^2$. Three selections cannot supply two copies of each prime. Four suffice, for example $5950,5951,5954,6006$. Thus even three inputs can require an extra position. [Original example, §1](https://www.renyi.hu/~p_erdos/1959-07.pdf)

## Formal statement and verification

The function $g(n)$ is the worst-case minimum number of selections. Each instance may use fewer. For example, the $n$ inputs $2,\ldots,n+1$ give an interval with only $n+1$ positions. The numbered problem uses distinct inputs at least 2. The Lean theorem also permits 1, as in the 1959 problem, and covers every integer starting point. An interval containing zero is covered by its singleton. [Statement](Statement.lean) · [Final theorems](Proof.lean)

The development retains the earlier proof of $g(n)\le(2+o(1))n$ and its strict-inequality formulation from 1992. The new pointwise proof applies separately at every $n$. [Asymptotic argument](Argument.md)

From a clean checkout of this branch, run the verifier at the repository root.

```sh
python3 scripts/verify.py --base 7f6a005afe96173301f80cf6b50539aa1502550c --fetch-cache
```

The pins are Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The verifier builds the modules, replays the proofs in the kernel and checks the transitive axioms. Both pointwise theorems use `propext`, `Classical.choice` and `Quot.sound`. [Axiom contract](axioms)

## Prior work and attribution

- **Erdős and Surányi** introduced the selection problem in 1959. Erdős distinguished the sharp asymptotic question from the stronger pointwise question in 1992. [Original paper](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [1992 restatement](https://hrj.episciences.org/125/pdf)
- **Haoyu Chen** proved the cubic-height $2n$ bound and gave a formal $12n$ bound for every $n$. Our finite linear separation and rounding lemmas adapt Chen’s CC0 Lean code. The primewise transport and cubic reduction also use his arguments. [Paper](https://doi.org/10.5281/zenodo.22660853) · [Exact source revision](https://github.com/chy4pro/erdos-708-explicit-upper-bounds/tree/dc150fd723184cc4e6f367aac6e7a8c9c7890f34)
- **Ziming Wang** combined a transfer theorem with Chen’s written atom inequality to obtain $10n$ and the asymptotic coefficient $56501/6400$. Wang also proved $2n$ for $M\ge16n^2$. **C. Bergström** subsequently used whole-cofactor peeling, rank rounding, and inequalities for weighted prime valuations to obtain $(56501/6400+o(1))n$. A second preprint studied telescoping and restricted prime weights. These are precursors of the reduction. The earlier asymptotic proof introduced independent thinning and a uniform error estimate for arbitrary real prime weights. [Wang’s manuscript](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/main/papers/main-paper/main.tex) · [Bergström’s linear bound](https://doi.org/10.5281/zenodo.24342718) · [Bergström’s telescoping estimates](https://doi.org/10.5281/zenodo.24366998)
- Subsequent work gave exact values for small sets and extended the $2n$ bound in several height ranges. A November 27, 2026 preprint obtains it for sufficiently large $n$ when $M\le 2.0001 n$ or $M\ge(n+3)^2$, among other partial results. [Finite cases $n=4,5$](https://hexagonmath.org/pdf/2611.00694v1) · [The case $n=7$](https://aixiv.science/abs/aixiv.261126.000004) · [November 27 preprint](https://aixiv.science/abs/aixiv.261127.000002)
- We checked the original papers, the three problem repositories, the linked claims and recent preprints. We found no earlier proof of the pointwise bound for unrestricted inputs. OpenAI Codex developed the new argument and Lean proof. An independent AI researcher audited the mathematics and its translation. [Erdős Problems catalogue](https://github.com/teorth/erdosproblems) · [Plasma research record](https://github.com/plasma-ai/erdos/tree/main/wiki/problems/integer_sequences/E0708) · [Formal Conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/4388)
