# Proof of Yang, Yerger and Zhou’s Conjecture 2 on pebbling weights for pendant hypercubes

Attach a pendant root $r$ to any vertex of the $m$-dimensional hypercube, $m\ge2$. A pebbling move removes two pebbles at a vertex and places one on a neighbor. We prove that every configuration $p$ of nonnegative integer piles from which no sequence of moves can put a pebble on $r$ satisfies

$$
\sum_{v\ne r}\frac{p(v)}{d(v,r)}
\le \sum_{v\ne r}\frac1{d(v,r)}.
$$

Here $d$ is graph distance. The weight is zero at $r$ and positive elsewhere. This proves Conjecture 2 of Yang, Yerger and Zhou [1]. The proof averages over the $m$ coordinate directions. The term left over in that average is precisely the quantity in Chung’s two-pebble bound [2].

## Two bounds on an ordinary cube

Identify a vertex with the set $X$ of coordinates differing from a designated target $\varnothing$. Put

$$
P=\sum_Xp(X),\qquad C=\sum_X\left\lceil p(X)/2\right\rceil,\qquad
F=\sum_X\left\lfloor p(X)/2\right\rfloor=P-C.
$$

We recall the joint induction for Chung’s bounds. A cube with $2^m$ vertices can supply one pebble to the target if $P\ge2^m$, and two if $C>2^m$. Both are immediate for one vertex. Split a larger cube into near and far faces of size $b=2^{m-1}$, with the target on the near face. Use subscripts $N,F$ for the two faces. The far target is the vertex opposite the target across the split.

If $P\ge2b$ and $C_F>b$, induction supplies two pebbles at the far target. Send one across. Otherwise, when $C_F\le b$, transfer every available pair from the far face across the split. The near face now has $P_N+F_F=P-C_F\ge b$ pebbles, enough for one by induction.

Suppose $C>2b$. If $C_N>b$ the near face already supplies two. Otherwise transfer exactly $t=\max(0,b-P_N)$ pairs from the far face. This is possible since each far pile contributes at most one more to $C_F$ than to $F_F$, so

$$
F_F\ge C_F-b>b-C_N\ge b-P_N.
$$

Each transfer decreases $C_F$ by one, and $t\le b-C_N$. The remaining far face still has $C_F-t>b$, while the near face has at least $b$ pebbles. Induction supplies one at the near target and two at the far target. Sending one across completes the proof.

## Averaging the faces

Now use the attachment vertex as target, so $d(X,r)=|X|+1$. Write $W(p)$ for the weighted sum. An unsolvable configuration has $p(\varnothing)\le1$ and $C\le2^m$, since two pebbles at the attachment reach $r$.

For each coordinate $i$ separately, transfer all available pairs toward the attachment across that coordinate. On the near face the resulting configuration is

$$
p_i(X)=p(X)+\left\lfloor p(X\cup\lbrace i\rbrace)/2\right\rfloor,\qquad i\notin X.
$$

It is still unsolvable. A pile on a nonempty $k$-set contributes $p(X)/(k+1)$ to each of $m-k$ near faces and $\lfloor p(X)/2\rfloor/k$ to each of the other $k$ folded configurations. Adding $\lceil p(X)/2\rceil$ gives $(m+1)p(X)/(k+1)$. At the attachment the same identity holds since $p(\varnothing)\le1$. Therefore

$$
(m+1)W(p)=\sum_{i=1}^m W(p_i)+C.
$$

For the all-ones configuration every folded face has all ones and $C=2^m$. Induction now bounds each term by its all-ones counterpart. The base case $m=0$ is the attachment inequality itself.

Lean constructs legal moves for both of Chung’s bounds and verifies the distance formula and averaging identity for an arbitrary attachment. OpenAI Codex assisted with the face argument and formal proof.

## References

1. M. Yang, C. Yerger and R. Zhou. [Lollipop and cubic weight functions for graph pebbling](https://doi.org/10.1007/s10878-024-01248-1). *Journal of Combinatorial Optimization* **49** (2025), article 16, §2, Conjecture 2.
2. F. R. K. Chung. [Pebbling in hypercubes](https://doi.org/10.1137/0402041). *SIAM Journal on Discrete Mathematics* **2** (1989), 467–472, Theorem 2.
