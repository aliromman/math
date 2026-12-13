# Proof of a corrected form of Aldous and Fill’s Example 7.22 on cyclic adjacent transpositions

**Abstract.** Place $m$ cards on a circle. At each step choose uniformly among a hold and the $m$ neighboring swaps. Starting from a uniform deck, count the steps until the first visit to an independent uniform target, counting zero if they agree initially. The mean hitting time $\tau_m$ satisfies

$$
\frac{\tau_m}{m!}=1+\frac2m+O(m^{-2}).
$$

Aldous and Fill [1, Example 7.22] predicted a coefficient of one. Two events contribute at first order. A hold returns the deck in one step, and repeating the first choice returns it in two.

## A finite return expansion

Fix the identity as target by symmetry. Let $N=m!$, let $\delta$ indicate the identity, and put $p_j=(P^j\delta)(1)$ for the transition operator $P$. For $m\ge3$ the moves are distinct and each is its own inverse. Thus $P$ is symmetric and $p_1=p_2=1/(m+1)$.

Aldous [2] obtained the leading asymptotic for adjacent swaps on a line. Here the cyclic shuffle admits a finite expansion in the return probabilities.

The hitting time has finite mean. Every permutation is a product of at most $m$ transpositions, each implementable by at most $2m$ adjacent swaps. Padding by holds gives a uniformly positive chance of hitting within each block of $2m^2$ steps for fixed $m$. Hence the means stopped at time $t$ tend to the full mean.

With $L=I-P$ and the counting inner product, write $E(f)=\langle f,Lf\rangle$. This is half the sum over decks of the expected squared change in $f$ after one move. For the mean time $h$ to the identity, $h(1)=0$ and $Lh=1$ away from the identity. Summing gives $Lh=1-N\delta$. Therefore $u=(\tau_m-h)/N$ has mean zero and

$$
Lu=\delta-1/N,\qquad E(u)=\tau_m/N.
$$

For mean-zero $f$ we have $\langle f,f\rangle\le B E(f)$ with $B=(2m^2)^2(m+1)$. Indeed, average $\sum_x(f(xg)-f(x))^2$ over uniform $g$ to get $2\langle f,f\rangle$. Telescope each difference along a word for $g$ of length at most $2m^2$. Cauchy–Schwarz costs one factor $2m^2$. For each step, translation permutes the starting decks, so its sum of squares is bounded by $2(m+1)E(f)$. Summing steps costs the second length factor.

By symmetry,

$$
E(f)-E(Pf)=\langle Lf,Lf+PLf\rangle.
$$

For $f=P^ju$ the right side is $p_{2j}+p_{2j+1}-2/N$. Sum for $0\le j<r$. Cauchy–Schwarz and the preceding inequality give $E(f)\le B\langle Lf,Lf\rangle$ on mean-zero functions, so the remainder satisfies

$$
0\le\frac{\tau_m}{N}-\sum_{j=0}^{2r-1}(p_j-1/N)
=E(P^ru)\le B(p_{2r}-1/N)\le Bp_{2r}.
$$

Already $r=2$ and $p_3\ge0$ give a lower bound $1+2/(m+1)-4/N$. For $m\ge5$ this exceeds $1+1/m$ by at least $1/(4m)$, using $(m-1)!\ge24$.

## Bounding the remainder

Consider a sequence of $k<m$ choices that returns the deck to its initial state. Some circle edge is unused. Cutting there turns the remaining edges into a path. If a swap edge occurs exactly once, a card crosses the cut at that edge and cannot return. Thus at most $\lfloor k/2\rfloor$ distinct edges occur. For fixed $k$, there are $O_k(m^{\lfloor k/2\rfloor})$ such sequences among $(m+1)^k$ choices. Hence $p_k=O_k(m^{-\lceil k/2\rceil})$.

Choose $r=7$. Returns at steps $3$ through $13$ contribute $O(m^{-2})$, and $B p_{14}=O(m^5 m^{-7})$. The first three returns give $1+2/(m+1)$, which proves the formula.

**Formal verification.** Lean proves convergence of the stopped means, the finite return estimate, the explicit gap for $m\ge5$ and the corrected asymptotic, and refutes the predicted error of order $m^{-2}$ about $1+1/m$. Discovered using GPT-6.2 Astra.

## References

1. D. Aldous and J. A. Fill. [Reversible Markov Chains and Random Walks on Graphs](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch7.S2.html). Monograph, Chapter 7, Example 7.22, pp. 255–256.
2. D. J. Aldous. [Random walks on finite groups and rapidly mixing Markov chains](https://www.numdam.org/item/SPS_1983__17__243_0/). *Séminaire de probabilités* **17** (1983), 243–297, §§4.10 and 8.
