# Proof of Khovanova and Wang’s Conjecture 7.1 on uniform final shadows in two-sided chip dispersion

**Abstract.** Start with $N\ge2$ chips in consecutive rooms of the integer line. In the final configuration one gap contains two empty rooms and all other gaps contain one. We prove Khovanova and Wang’s Conjecture 7.1 [1] that the exceptional gap is uniform among its $N-1$ possible positions. The proof uses a rational function whose conditional mean is unchanged by every move.

## The process and its terminal states

Choose uniformly among adjacent occupied pairs. Move the left chip to the nearest vacancy on the left and the right chip to the nearest vacancy on the right. Continue until no pair remains. A *shadow* records the configuration up to translation. Uniformity concerns shadows, since the probabilities of individual locations can differ.

Order the occupied rooms as $x_0<\cdots<x_{N-1}$ after each move. Put $w_i=x_i-2i$ and translate initially so that the $w_i$ are $N-1,N-2,\ldots,0$. In a maximal consecutive run these numbers descend by one from $H$ to $L$. A cut at an adjacent pair shifts the rooms of the left part one step left and those of the right part one step right, when read in rank order. If the cut separates $p+1$ from $p$, this replaces the two extremes $H,L$ in the multiset by $p,p+1$.

Thus all $w_i$ stay in $[0,N-1]$. Also $w_j\le w_i+1$ for $i\le j$ persists. Within the run the only increase across ranks is the unit rise at the cut. For comparisons with outside ranks, the new values remain between the old extremes, so the old comparisons with those extremes suffice.

The integer $\sum_i2^i w_i$ strictly increases. The gain at the first rank moving right exceeds all preceding losses. Boundedness therefore gives a common finite stopping time bound. At termination the $w_i$ are nondecreasing and the last cut left a strict rise. They consist of $r$ copies of $h$ followed by $N-r$ copies of $h+1$, where $1\le r<N$. This puts the double gap after the first $r$ chips.

## A conserved rational function in expectation

Set $F_w(z)=\prod_i(z-w_i)^{-1}$. Conditional on choosing a given run, each $p=L,\ldots,H-1$ occurs once among its equally likely cuts. The unchanged factors cancel in the comparison because

$$
\sum_{p=L}^{H-1}\frac1{(z-p)(z-p-1)}
=\frac1{z-H}-\frac1{z-L}
=\frac{H-L}{(z-L)(z-H)}.
$$

Dividing by $H-L$ recovers the old pair of factors. Hence the conditional expectation of the new function equals $F_w$, also after averaging over runs with their actual selection probabilities.

For each $j\ge1$ sum the Laurent coefficients of $(z-h)^{-j}$ over integer poles $h$. These sums are linear and translation invariant. Initially all poles are simple and the residues sum to zero because the function decays as $O(z^{-2})$ at infinity. Thus the whole vector of sums has expectation zero at termination, by iterating to the common time bound and holding after absorption.

## The only relation among shadows

Let $V(a,b)$ denote this vector for $a$ copies of $h$ and $b$ copies of $h+1$. With $e_j$ the unit vector of pole order $j$, partial fractions give

$$
V(0,j)=V(j,0)=e_j,\qquad V(a,b)=V(a-1,b)-V(a,b-1)\quad(a,b>0).
$$

If $\sum_{r=1}^{N-1}p_rV(r,N-r)=0$, the recurrence gives

$$
(p_1-p_{N-1})e_{N-1}+\sum_{r=1}^{N-2}(p_{r+1}-p_r)V(r,N-1-r)=0.
$$

All vectors in the sum have pole order at most $N-2$, so $p_1=p_{N-1}$. By induction from the single coefficient at $N=2$, the successive differences are constant. They sum to zero, hence vanish. Taking the $p_r$ to be the terminal probabilities yields $p_r=1/(N-1)$.

**Formal verification.** Lean identifies cuts with adjacent occupied pairs and proves termination and the Laurent coefficient identities. With $n=N-1$ it verifies that the indicator of each of the $n$ possible final shadows has expectation $1/n$ at all sufficiently late times. Discovered using GPT-6.2 Astra.

## Reference

1. T. Khovanova and R. Wang. [Ending states of a special variant of the chip-firing algorithm](https://ecajournal.kms-ks.org/Volume2024/ECA2024_S2A20.pdf). *Enumerative Combinatorics and Applications* **4** (2024), no. 3, S2R20, §7.1, Conjecture 7.1.
