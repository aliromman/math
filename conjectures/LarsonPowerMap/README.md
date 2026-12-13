# Solution to Larson’s Question 2 on optimal power maps of symmetric groups

**Abstract.** A power map on $S_n$ with the largest possible number of components, excluding the identity map, acts nontrivially on just one cycle length. This reduces Larson's optimization problem to a comparison of rational weights. The rule gives all maximizing exponents without enumerating permutations.

## The rule

For $g\in S_n$ join $g$ to $g^a$, ignoring orientation and loops. Write $N(a,S_n)$ for the number of connected components. Larson asks which exponents $2\le a<L$ maximize this number, where $L=\operatorname{lcm}(1,\ldots,n)$ is the exponent of $S_n$. Indeed, disjoint cycle lengths determine the order of a permutation, and each individual length occurs.

**Theorem.** For $n\le2$ the range is empty. Otherwise take each $k\ge2$ with $n/2<k\le n$, and let $B_k$ be the least common multiple of all lengths from 1 to $n$ except $k$. Form

$$
a=1+jB_k,\qquad 1\le j\le k.
$$

Retain $a<L$ with $a\not\equiv1\pmod k$. When $k$ is an odd prime, also require $a\equiv-1\pmod k$. Assign the following weights.

| Exceptional length | $w(k)$ |
| --- | --- |
| $k=2$ | $1/2$ |
| Odd prime $k$ | $1/(2k)$ |
| Composite $k$ with least prime factor $p$ | $(1-1/p)/k$ |

Every retained pair gives $N(a,S_n)=n!(1-w(k))$. The exponents of least weight are precisely the maximizers.

For instance $L=840$ at $n=8$. The unique optimum is $421$, fixing everything except eight-cycles, which it pairs with their fifth powers. The count is $40\thinspace 320-5\thinspace 040/2=37\thinspace 800$.

## Why only one length changes

Each weak component of a finite map has exactly one periodic orbit. Thus a moved point on an orbit of length $d\ge2$ accounts for a loss of $1-1/d$ components relative to the identity. A nonperiodic point accounts for a loss of one. In particular the loss is at least half the number of moved points.

Call $k$ exceptional if $a\not\equiv1\pmod k$. The cycle containing a specified letter has length $k$ in exactly

$$
\binom{n-1}{k-1}(k-1)!(n-k)!=(n-1)!
$$

permutations. Each is moved if $k$ is exceptional. Two exceptional lengths would therefore cost at least $(n-1)!$ components.

By Bertrand's postulate there is an odd prime $n/2<p\le n$ for $n\ge3$. Only $p$ among the lengths is divisible by $p$, so the Chinese remainder theorem gives $a\equiv1\pmod{B_p}$ and $a\equiv-1\pmod p$ in the permitted range. This pairs the $n!/p$ permutations containing a $p$-cycle and fixes all others. Its loss $n!/(2p)$ is strictly smaller than $(n-1)!$.

The exponent range excludes the identity map. Thus an optimum has exactly one exceptional length $k$. It must exceed $n/2$, since otherwise $2k$ would also be exceptional. All such exponents occur among the trials because $B_k\mid a-1$ and $L\le k B_k$.

## Loss at a single length

A long cycle of length $k>n/2$ is unique when present. Choosing its letters and ordering it gives $\binom nk(k-1)!(n-k)!=n!/k$ affected permutations.

For an odd prime $k$, inversion attains the smallest possible loss per moved point, namely $1/2$. Any exponent attaining this must have $a^2\equiv1\pmod k$ and $a\not\equiv1\pmod k$, hence must act by inversion. For $k=2$ the exponent is even, so every affected permutation loses its transposition and becomes fixed after one step.

For composite $k$, put $u=a-1$ and let $p$ be its least prime factor. Both $p$ and $k/p$ are proper divisors of $k$, hence divide $u$. Therefore $k\mid u^2$ and $k\mid pu$, while $k\nmid u$. The binomial theorem gives $a^d\equiv1+du\pmod k$. The additive order of $u$ modulo $k$ divides $p$ and exceeds one, hence equals $p$. Every affected orbit has length $p$. This gives exactly the listed weights.

**Formal verification.** Lean proves the equivalence with maximization for the connected components of the power graph and checks the example at $n=8$. OpenAI Codex assisted with the argument and formal proof.

## Reference

M. Larson, [Power maps in finite groups](https://math.colgate.edu/~integers/t58/t58.pdf#page=14), *Integers* **19** (2019), A58, Lemma 1 and Question 2.
