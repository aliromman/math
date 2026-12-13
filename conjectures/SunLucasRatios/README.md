# Disproof of the Lucas-sequence assertion in Sun’s Conjecture 3.1 on successive root ratios

**Abstract.** The Lucas sequence with parameters $A=3$, $B=-26$ has an increase in the ratio of successive roots between indices five and six. This disproves the uniform starting index in Sun's Conjecture 3.1.

## The fixed starting index

Let $u_0=0$, $u_1=1$ and $u_{n+2}=Au_{n+1}-Bu_n$. Write

$$
R_n=\frac{u_{n+1}^{1/(n+1)}}{u_n^{1/n}}.
$$

Sun [1] proposed that $R_n$ decreases strictly for $n\ge4$ and tends to one whenever $A,B$ are integers satisfying

$$
A>1,\qquad B\ne0,\qquad A^2>4B,\qquad A>2\ \text{or}\ B\ge-9.
$$

Hou, Sun and Wen [2, Theorem 1.1] proved eventual decrease, allowing the starting index to depend on the parameters. They also proved decrease from index four for the Fibonacci sequence. The question here is whether four works throughout Sun's range.

## Counterexample

Take $A=3$ and $B=-26$. The last hypothesis holds because $A>2$, and $9>-104$ gives the discriminant condition. The recurrence is now $u_{n+2}=3u_{n+1}+26u_n$, so the first eight terms, beginning at index zero, are

$$
0,\quad1,\quad3,\quad35,\quad183,\quad1459,\quad9135,\quad65339.
$$

All terms after index zero are positive. Hence $R_5<R_6$ is equivalent to

$$
9135^{1/3}<1459^{1/5}65339^{1/7}.
$$

Raising to the power $105$ reduces this to an integer comparison. Repeated squaring gives

$$
9135^{35}<43\cdot10^{137}<47\cdot10^{137}<1459^{21}65339^{15}.
$$

Thus there is an increase even after index four.

Lean negates the conjunction in Conjecture 3.1 by this comparison, clearing the two sixth roots separately with exponent $210$. The counterexample concerns only the starting index for general Lucas sequences. It leaves the limit and the two Fibonacci assertions untouched. Discovered using GPT-6.2 Astra.

## References

1. Z.-W. Sun. [Conjectures involving arithmetical sequences](https://arxiv.org/pdf/1208.2683v9#page=8). arXiv:1208.2683v9 (2013), pp. 8–9, Conjecture 3.1.
2. Q.-H. Hou, Z.-W. Sun and H. Wen. [On monotonicity of some combinatorial sequences](https://doi.org/10.5486/PMD.2014.5817). *Publicationes Mathematicae Debrecen* **85** (2014), 285–295.
