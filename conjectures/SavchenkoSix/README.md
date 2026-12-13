# Proof of Savchenko’s conjecture on the minimum number of directed six-cycles in a regular tournament

The carousel minimizes the number of directed six-cycles among regular tournaments of every odd order. We prove Savchenko’s conjecture [1, 2] by expressing the difference in cycle counts through principal minors of a skew-symmetric matrix. A single inequality on seven vertices then gives a quantitative lower bound at every larger order.

## The theorem

A regular tournament $T$ on $n=2r+1$ vertices has outdegree $r$ at every vertex. In the carousel $R_n$, vertex $i$ beats the next $r$ vertices clockwise, with labels taken modulo $n$. Write $c_6(T)$ for the number of directed cycles on six distinct vertices, up to cyclic rotation.

Let $S$ be the sign matrix, with $S_{ij}=1$ for $i\to j$, $S_{ij}=-1$ for $j\to i$, and $S_{ii}=0$. For a subset $U$ let $S_U$ be the corresponding principal submatrix. Put

$$
D_k(T)=\sum_{|U|=k}(\det S_U-1).
$$

**Theorem.** For $n\ge7$,

$$
c_6(T)-c_6(R_n)\ge\frac{n-6}{16}D_4(T)\ge0.
$$

For smaller odd orders both cycle counts vanish.

## A seven-vertex inequality

For a skew-symmetric matrix of even order, its determinant is the square of its Pfaffian. At order four the Pfaffian is $S_{12}S_{34}-S_{13}S_{24}+S_{14}S_{23}$. Thus each four-vertex determinant is one or nine.

Multiplying any row and the corresponding column by $-1$ preserves all principal determinants. In $R_n$, perform this operation at each vertex $i>r$, numbering from zero. Ordering by increasing $2i\bmod n$ then gives the transitive sign matrix. Indeed, the order within each half is unchanged and a pair $i\le r<j$ comes in this order precisely when $j-i>r$. In a transitive sign matrix every upper entry is one, so the alternating first-row expansion of each even Pfaffian gives one by induction. Consequently $D_4(R_n)=D_6(R_n)=0$.

We need the following finite inequality, valid even without regularity. On seven vertices,

$$
D_6\le 3D_4.
$$

Switch signs to make the first vertex beat every other vertex. Order the remaining six along a directed path. Such a path can be built by inserting each new vertex just before the first one it beats, or at the end if it beats none. These choices fix eleven of the 21 signs. The following exhaustive calculation specifies the remaining check. For an increasing list $U=(u_1,\ldots,u_{2a})$ compute $P(\varnothing)=1$ and

$$
P(U)=\sum_{j=2}^{2a}(-1)^j S_{u_1u_j}P(U\setminus\lbrace u_1,u_j\rbrace).
$$

This is the Pfaffian expansion. Only upper entries are needed.

~~~text
for each assignment of ±1 to pairs (i,j) with 1 ≤ i < j−1 and j ≤ 6:
    set S[0,j] = 1 for j = 1,...,6
    set S[i,i+1] = 1 for i = 1,...,5
    for k in {4,6}:
        D[k] = sum of P(U)^2 − 1 over all k-subsets U of {0,...,6}
    check D[6] ≤ 3 D[4]
~~~

All $2^{10}$ assignments pass. Summing over seven-vertex subsets now counts each six-set $n-6$ times and each four-set $\binom{n-4}3$ times. Therefore

$$
(n-6)D_6\le3\binom{n-4}3D_4,\qquad
D_6\le\binom{n-4}2 D_4.
$$

## From closed walks to simple cycles

Let $A$ be the adjacency matrix. Let $t_v$ and $t_e$ count directed triangles through a vertex or an arc. The $r^2$ directed two-step walks starting at $v$ include exactly $\binom r2$ ending among its outneighbors. Thus $t_v=r(r+1)/2$.

In a closed walk of length six, a repeated vertex must occupy opposite positions, since a tournament has neither loops nor directed two-cycles. Imposing one opposite equality gives two triangles sharing a vertex. Imposing two gives two triangles sharing an arc, and imposing all three gives a triangle traversed twice. Inclusion–exclusion over the three opposite pairs gives

$$
6c_6=\operatorname{tr} A^6-3\sum_v t_v^2+3\sum_e t_e^2-\sum_v t_v.
$$

An unordered pair of distinct triangles sharing $a\to b$ gives a directed four-cycle. If their third vertices are $c,d$ with $c\to d$, it is $a\to b\to c\to d\to a$. Conversely, the two chords of each four-cycle determine the pair uniquely. Indeed, the chord tails must be adjacent. Rotate to write the cycle as $x,y,z,w$ with chords $x\to z$ and $y\to w$. The two triangles then share $w\to x$. Hence $\sum_e\binom{t_e}2=\operatorname{tr} A^4/4$. Also $\sum_e t_e=\sum_v t_v$.

Let $\Delta$ denote the value for $T$ minus the value for $R_n$. The vertex terms cancel, leaving

$$
6\Delta c_6=\Delta\operatorname{tr} A^6+\tfrac32\Delta\operatorname{tr} A^4.
$$

## Evaluating the traces

With $J$ the all-ones matrix, $2A=S+J-I$ and $SJ=JS=0$ by regularity. The terms involving $J$ cancel upon subtraction. Odd traces of $S$ vanish, and $\operatorname{tr} S^2=-n(n-1)$. Expanding the two powers thus gives

$$
64\cdot6\Delta c_6=\Delta\operatorname{tr} S^6+21\Delta\operatorname{tr} S^4.
$$

Write $e_k$ for the sum of the principal minors of order $k$. Odd $e_k$ vanish and $e_2=\binom n2$. Newton’s identities give

$$
\operatorname{tr} S^4=2e_2^2-4e_4,\qquad
\operatorname{tr} S^6=-2e_2^3+6e_2e_4-6e_6.
$$

Since $\Delta e_k=D_k(T)$ for $k=4,6$, we obtain the exact identity

$$
64\Delta c_6=\left(\binom n2-14\right)D_4(T)-D_6(T).
$$

The seven-vertex inequality finishes the proof because $\binom n2-14-\binom{n-4}2=4(n-6)$.

Lean verifies the enumeration, averaging, walk correction and trace identities. It counts all six choices of starting vertex on both sides of the inequality. OpenAI Codex assisted with the local inequality, cycle identity and formal proof.

## References

1. S. V. Savchenko. [On 5-cycles and 6-cycles in regular n-tournaments](https://doi.org/10.1002/jgt.21914). *Journal of Graph Theory* **83** (2016), 44–77.
2. S. V. Savchenko. [On the number of 8-cycles for two particular regular tournaments of order N with diametrically opposite local properties](https://arxiv.org/abs/2403.07629). arXiv:2403.07629 (2024).
