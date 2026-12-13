# Disproof of the Aliste-Prieto–de Mier–Zamora conjecture on the smallest trees with the same restricted U-polynomial

Two nonisomorphic trees on 32 vertices give identical component-size distributions after deletion of any number of edges up to five. Aliste-Prieto, de Mier and Zamora [1] predicted that 34 vertices were necessary. We show that their proposed minimum is too large at every cut depth $m\ge5$, and give a quadratic upper bound in place of the conjectured exponential growth.

## The extremal question

For a finite tree $T$, each choice of at most $m$ edges to delete contributes a monomial $\prod_C x_{|C|}$ to $U_m(T)$, with $C$ ranging over the components left after deletion. Write $\Phi(m)$ for the least common order of two nonisomorphic unrooted trees with equal $U_m$. Conjecture 15 of [1] predicts, for $h\ge1$,

$$
\Phi(2h)=6\cdot2^h-2,\qquad
\Phi(2h+1)=18\cdot2^{h-1}-2.
$$

We prove $\Phi(m)\le3(m+1)^2$ for $m\ge1$. The following pair gives the first failure of the proposed formula beyond the known cases $m=2,3,4$.

![Two trees of order 32. Only the right tree has adjacent vertices of degrees six and four.](trees.svg)

## Two exchanges of branches

Use the rooted polynomial of [1], keeping a variable $t$ for each cut and replacing the factor for the root component of size $s$ by $z^{s-1}$. Thus the one-vertex tree has polynomial one. The linear operation $L(z^j)=x_{j+1}$, with coefficients in the ordinary component variables and $t$, forgets the root. Equality through $m$ cuts means equality modulo $t^{m+1}$ after applying $L$.

Use the same symbol for a rooted tree and its polynomial. Identifying two roots gives the product $ab$. The cuts in the two trees are independent, and root components of sizes $r,s$ merge into one with exponent $(r+s-1)-1=(r-1)+(s-1)$. Adding a new root by an edge gives

$$
H(a)=za+tL(a),
$$

according as the edge is kept or cut. Write $J(a,b)=aH(b)$ for joining the two roots by an edge and retaining the first root.

These operations generate every finite tree. Choose a root, apply $H$ to each child subtree and identify the new roots.

Suppose $P=(a,b)$ and $Q=(c,d)$ satisfy $t^i\mid a-b$ and $t^j\mid c-d$. Consider first the pair

$$
E(P,Q)=\big(J(ac,bd), J(ad,bc)\big).
$$

Keeping the joining edge gives the same product $zabcd$. Cutting it gives the unrooted difference

$$
t\big[L(ac)L(bd)-L(ad)L(bc)\big].
$$

Subtracting the second row from the first and the second column from the first in this determinant supplies factors $t^i$ and $t^j$. Thus the unrooted trees agree through $i+j$ cuts.

We can also retain a new root between the two sides, forming

$$
A(P,Q)=\big(H(ac)H(bd),H(ad)H(bc)\big).
$$

The rooted difference is the analogous determinant with $H$ in place of $L$. After the same subtractions and division by $t^{i+j}$, one obtains the determinant with $a,c$ replaced by $(a-b)/t^i,(c-d)/t^j$. Modulo $t$, the operation $H$ is multiplication by $z$, so this determinant vanishes. The new rooted difference is divisible by $t^{i+j+1}$.

## The small pairs

Let $P_1=(x,y)$ consist of the three-vertex path rooted at its middle and at an end. Its polynomials agree modulo $t$, and $L(x)=L(y)$. Set $P_2=(J(x,y),J(y,x))$. Its difference is $tL(x)(x-y)$, divisible by $t^2$. Now put

$$
P_3=A(P_1,P_1),\qquad P_4=A(P_1,P_2),\qquad P_5=A(P_2,P_2).
$$

The two members of $P_i$ have equal order, respectively $3,6,11,17,23$, and their difference is divisible by $t^i$. The picture shows $E(P_2,P_3)$. Only its second tree has adjacent vertices of degrees six and four.

To check all the pairs for nonisomorphism, sum over two-colorings of the vertices, weighting each red vertex by 17 and each edge between different colors by 2. Call this unrooted invariant $Z$. Store the two sums $(a,b)$ with root red or blue, omitting the root’s own weight. Then $Z=17a+b$. The one-vertex tree has pair $(1,1)$, root identification multiplies componentwise, and planting sends

$$
(a,b)\longmapsto(17a+2b,34a+b).
$$

These rules follow by conditioning on the old root color. They give the last column below, where unequal residues suffice.

| $m$ | Pair | Order | Predicted minimum | Two values of $Z$ modulo 101 |
|---:|---|---:|---:|---|
| 5 | $E(P_2,P_3)$ | 32 | 34 | $60,1$ |
| 6 | $E(P_3,P_3)$ | 42 | 46 | $69,81$ |
| 7 | $E(P_3,P_4)$ | 54 | 70 | $84,54$ |
| 8 | $E(P_4,P_4)$ | 66 | 94 | $2,77$ |
| 9 | $E(P_4,P_5)$ | 78 | 142 | $39,28$ |

## Quadratic growth of the upper bound

Starting at $P_1$, iterate $P\mapsto A(P,P)$. The order changes from $n$ to $4n-1$ and the exponent of guaranteed divisibility from $i$ to $2i+1$. After $k$ steps the order is $(8\cdot4^k+1)/3$ and the trees agree through $2^{k+1}-2$ cuts.

To see that each step gives different unrooted trees, suppose the two input color sums are $(a,b)$ and $(c,d)$, with positive entries, $b<4a$, $d<4c$ and $ad\ne bc$. The initial pairs $(361,1225)$ and $(393,681)$ satisfy these conditions. In each output the second coordinate is less than four times the first, since planting makes the ratio less than two. Substitution shows that the first output exceeds the second by $34(ad-bc)^2$ in **each** coordinate. Hence their totals $Z$ differ. They remain nonproportional because the second output

$$
\big((17ac+2bd)^2,(34ac+bd)^2\big)
$$

has unequal coordinates by $bd<16ac$. This proves the induction.

Take $k=\lfloor\log_2(m+1)\rfloor$ for $m\ge1$. Then $k\ge1$ and $2^k\le m+1<2^{k+1}$. The agreement reaches $m$ cuts and the order is at most $3(m+1)^2$.

For $10\le m\le13$ the third iterate already suffices, with order 171 and agreement through 14 cuts. For $m=14,15$ the quadratic bound is strictly below the prediction by substitution. The inequality persists in steps of two, since the prediction more than doubles while $(m+3)^2<2(m+1)^2$.

Lean verifies the polynomial expansion over graph edge subsets, nonisomorphism as unrooted graphs, the quadratic bound and the pointwise counterexamples. The bounds leave the exact value at five cuts undetermined and give no pair agreeing at every cut depth. Discovered using GPT-6.2 Astra.

## Reference

1. J. Aliste-Prieto, A. de Mier and J. Zamora. [On the smallest trees with the same restricted U-polynomial and the rooted U-polynomial](https://doi.org/10.1016/j.disc.2020.112255). *Discrete Mathematics* **344** (2021), article 112255, §4, Conjecture 15 and Proposition 16.
