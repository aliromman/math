# Proof of Conjecture 1.11 on the mean length of the accelerated Zeckendorf game

**Abstract.** Starting with $n$ ones, the accelerated Zeckendorf game has expected length $O((\log n)^3)$. This proves the sublinear mean conjectured by Garcia-Fernandezsesma and coauthors [1, Conjecture 1.11]. The proof uses the fact that a rule with many possible batch sizes is both more likely to be chosen and more effective when chosen.

## The game and the bound

Number the Fibonacci denominations $f_0=1,f_1=2,f_2=3,\ldots$. A unit move combines $f_i,f_{i+1}$ into $f_{i+2}$ or replaces two equal coins by the rule

$$
1+1\to2,\qquad 2+2\to1+3,\qquad
f_i+f_i\to f_{i-2}+f_{i+1}\quad(i\ge2).
$$

In one turn choose a rule, including its index, and apply a positive number of disjoint copies at once. All legal pairs of rule and batch size are equally likely. Play ends when no move is legal.

**Theorem.** Write $E_n$ for the mean number of turns from $n$ ones and put $L=2(1+\lfloor\log_2(n+1)\rfloor)$. Then

$$
E_n\le18L(2L+6)\log(1+5n).
$$

Thus $E_n/n\to0$. The bound leaves a gap between the logarithmic minimum length in [1] and this cubic logarithmic upper bound on the mean.

## Expected progress in one turn

Assign weight $5$ to $f_0$ and weight $2i+6$ to $f_i$ for $i\ge1$. Let $V$ be total weight. Direct substitution gives a drop of at least one for each unit move. In particular the first two equal-coin moves drop the weight by two and one respectively. A batch of size $j$ decreases $V$ by at least $j$, so play ends within $5n$ turns.

The total face value remains $n$. Since $f_{2i}\ge2^i$ by induction, every occupied index is below $L$. With $m$ coins we therefore have $V\le(2L+6)m$.

Let $c_r$ be the largest legal batch for rule $r$, taking zero if unavailable. Write

$$
K=\sum_r c_r,\qquad B=\sum_r c_r(c_r+1)/2.
$$

There are $K$ possible moves and their batch sizes sum to $B$. A denomination with $a$ coins contributes $\lfloor a/2\rfloor$ to $K$ from its equal-coin rule alone. Hence $m\le2K+L$. There are at most $2L$ relevant rules, so Cauchy–Schwarz gives

$$
K^2\le2L\sum_r c_r^2\le4LB.
$$

Since $K\le B$, it follows that $mK\le2K^2+LK\le9LB$. Thus at any nonterminal state the expected batch size $B/K$ is at least $V/A$, where $A=9L(2L+6)$.

## From progress to duration

If a batch of size $j$ leaves weight $W$, integration of $1/(1+x)$ gives

$$
\log(1+V)-\log(1+W)\ge\frac{V-W}{1+V}\ge\frac{j}{1+V}.
$$

The conditional expected drop of $2A\log(1+V)$ is therefore at least $2V/(1+V)\ge1$ while play continues. Freeze the process at termination. Summing expected drops through turn $5n$ bounds the sum of the probabilities that each turn is played, namely $E_n$, by the initial potential. This proves the stated bound.

For $u=\log(1+5n)\ge1$ put $C=2(1+1/\log 2)$. Then $L\le2(1+u/\log 2)\le Cu$, so $E_n\le18C(2C+6)u^3$. Dividing by $n$ gives the conjectured limit.

**Formal verification.** Lean identifies the supremum of the finite-horizon means with the mean through turn $5n$. It checks both bounds and proves the limit. Discovered using GPT-6.2 Astra.

## Reference

1. D. Garcia-Fernandezsesma, S. J. Miller, T. Rascon, R. Vandegrift and A. Yamin. [The accelerated Zeckendorf game](https://www.mathstat.dal.ca/FQ/Papers/62-1/milleretal04072023.pdf). *The Fibonacci Quarterly* **62** (2024), 3–14, Definition 1.2 and Conjecture 1.11.
