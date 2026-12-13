# Proof of Janson and Linusson’s conjecture on the probability of the Alabama paradox under Hamilton’s method

When the number of seats increases by one, Hamilton’s largest-remainder method can take a seat away from a state. For fixed rationally independent population shares, the limiting frequency of house sizes at which **at least one** state loses exists and is at most $1-2/e$. This proves the conjecture of Janson and Linusson [1], whose examples approach the bound as the number of states increases.

## The model

Let $p_1,\ldots,p_m>0$ sum to one, with $\sum_j a_jp_j=0$ for integers $a_j$ only when all $a_j=0$. At house size $n$, give state $j$ its lower quota $\lfloor np_j\rfloor$, then distribute the remaining seats one per state in decreasing order of fractional remainder. Denote the allocation by $a(n)$. For $m=1$ a loss is impossible. Assume $m\ge2$. At positive house sizes no quota is integral and no two remainders tie, by rational independence and $\sum_j p_j=1$.

We study

$$
\lim_{N\to\infty}\frac1N
\lvert\lbrace 1\le n<N:\ a_j(n+1)<a_j(n)\ \text{for some }j\rbrace\rvert.
$$

Write $\langle x\rangle=x-\lfloor x\rfloor$. We use the fact that the fractional parts of $n v$ are uniformly distributed on the unit cube when no nonzero integer vector $b$ has $b\cdot v\in\mathbb Z$. Indeed, the averages of $\exp(2\pi i n b\cdot v)$ tend to zero by geometric summation. Approximation by trigonometric polynomials gives the assertion for continuous functions on the torus and then for sets with boundary of measure zero.

Apply this to $(p_1,\ldots,p_{m-1})$. An integer relation with an integer constant would give a relation among all shares by substituting $1=\sum_j p_j$. The last remainder is determined modulo one by the others, as their total is integral. Adding $p_j$ to each old remainder determines the floor increments and the new remainders. Away from finitely many hyperplanes of wraps and ties, these increments, the numbers of extra seats and the two rankings are locally constant. Thus the loss event has boundary of measure zero and its frequency has a limit.

## Keep the old cutoff

Since the remainders are positive and sum to an integer, at least one extra seat is awarded. Call the last state to receive one the *flag* $i$ and put $c=\langle np_i\rangle$. Then

$$
a_j(n)=\lfloor np_j+1-c\rfloor.
$$

Keep $c$ fixed while replacing $n$ by $n+1$. These provisional allocations never decrease. State $j$ gains a seat exactly when

$$
\langle n(p_j-p_i)\rangle\ge 1-p_j.
$$

State $i$ itself cannot gain. With at most one gain the provisional total is at most $n+1$, so Hamilton’s rule retains every provisional seat and fills any vacancy by lowering the cutoff. A loss requires at least two gains.

We justify the limiting independence behind this test, following the flag idea of [1]. Fix $i$ and set $y_j=p_j-p_i$ for $j\ne i$. The cutoff at $i$ is correct precisely when

$$
\sum_{j\ne i}\lfloor ny_j\rfloor\equiv n\pmod m.
$$

Indeed, the provisional total at size $n$ is the sum on the left plus $m(\lfloor np_i\rfloor+1)$. It differs from $n$ by less than $m$, and equals $n$ exactly at the last winner.

Choose an integer vector $e$ with one coordinate one and the rest zero. The vector $(y-e)/m$ satisfies the uniform distribution criterion. Otherwise an integer combination of the $y_j$ would be integral. As a combination of the shares its coefficients sum to zero, whereas an integer constant represented using $\sum p_j=1$ has all coefficients equal. Independence forces them all to vanish.

Divide each coordinate of the uniform cube for $n(y-e)/m$ modulo one into $m$ equal intervals. The interval indices are independent uniform residues. Rescaling each interval to unit length gives positions $\langle ny_j\rangle$. Their joint distribution is uniform on the cube for every choice of the indices. The congruence requires just that the indices sum to zero modulo $m$. Hence the limiting weight of flag $i$ is $1/m$, and conditional on it the other gains are independent Bernoulli trials of probabilities $p_j$.

## The probability of at most one gain

Adding an independent trial of probability $p_i$ can only increase the chance of two or more successes. In the full set of trials the probability of at most one success is

$$
P=\prod_j(1-p_j)\left(1+\sum_j\frac{p_j}{1-p_j}\right).
$$

For $0\le x<1$,

$$
\log(1-x)+x\log\frac{2-x}{1-x}\ge x(\log2-1).
$$

Indeed, the difference vanishes at zero and has derivative $\log t-1+1/t\ge0$ for $t=(1-x/2)/(1-x)\ge1$. The parenthesis in $P$ is the weighted mean of $(2-p_j)/(1-p_j)$ with weights $p_j$. Concavity of the logarithm and the scalar inequality therefore give $\log P\ge\log2-1$. Each flag has limiting loss probability at most $1-P\le1-2/e$, proving the result.

Lean verifies the allocation comparison, equidistribution and frequency limit, flag weights and probability inequality. Discovered using GPT-6.2 Astra.

## Reference

1. S. Janson and S. Linusson. [The probability of the Alabama paradox](https://doi.org/10.1239/jap/1346955333). *Journal of Applied Probability* **49** (2012), 773–794, conjecture after Corollary 2.3. See also [preprint, Corollary 2.4 and Example 7.2](https://arxiv.org/pdf/1104.2137).
