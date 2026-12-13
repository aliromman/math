# Two-site branch exchanges and a finite three-site search in Stanley’s tree isomorphism question

If exchanging two rooted branches of a tree preserves its chromatic symmetric function, the two trees are isomorphic. We prove this by factoring the change in a two-spin polynomial into an attachment term and a term depending only on the host. For a separate family with three attachment sites, exact evaluations distinguish all 111,144 trees tested, of orders 49, 61, 73 and 85.

Stanley [1] asked whether the chromatic symmetric function

$$
X_T=\sum_{\kappa}\prod_{v\in V(T)} x_{\kappa(v)}
$$

determines a finite unrooted tree up to isomorphism. The sum ranges over proper colorings by positive integers. Heil and Ji [2] verified the assertion for all trees through order 29. The results here concern particular constructions and leave the general question unresolved.

## An invariant for two attachments

Give each vertex a sign. Sum $z^{n_+}a^b$ over sign assignments, where $n_+$ counts plus vertices and $b$ counts edges with opposite signs. Denote this polynomial by $Z(T)$ and its two parts with the root of a rooted tree $S$ fixed by $P_S^+,P_S^-$.

The function $X_T$ determines $Z(T)$. Expand each edge factor as $a+(1-a)\mathbf1_{\mathrm{equal}}$. Choosing the second term on an edge set $F$ forces constant signs on the components of $(V,F)$, giving the contribution

$$
a^{|E|-|F|}(1-a)^{|F|}\prod_C(1+z^{|C|}).
$$

Stanley’s power-sum expansion [1, Theorem 2.5] has one term $(-1)^{|F|}\prod_C p_{|C|}$ per $F$, with $p_j$ the power sum of degree $j$. For a tree, $|F|=|V|-c$ where $c$ is the number of components, so the sizes determine the sign. Consequently each power-sum coefficient determines how many edge sets have those sizes.

Choose distinct sites $u,v$ in a tree $H$. Identify the roots of $A,B$ with $u,v$, respectively, to form $T$, and exchange them to form $T'$. Assignments with the same sign at both sites cancel. For opposite signs the product of three rooted contributions counts the plus site twice. Separating the two orders of the signs yields

$$
z\big(Z(T)-Z(T')\big)
=\big(P_{(H,u)}^+-P_{(H,v)}^+\big)
 \big(P_A^+P_B^- - P_A^-P_B^+\big).
$$

## Why either vanishing factor gives an isomorphism

We recall the rooted reconstruction argument of Law and Scott [3]. For each child subtree $D$ put $F_D=P_D^++aP_D^-$ and $F_D^{\ast}=z^{|D|}F_D(1/z)$. Reversing all signs gives

$$
P_S^+=z\prod_D F_D,\qquad P_S^-=\prod_D F_D^{\ast}.
$$

In $\mathbb Z[a][z]$, $F_D$ is monic with constant term $a$ and reduces to $z^{|D|}$ modulo $a$, since only constant sign assignments survive. Eisenstein’s criterion makes it irreducible. Its reciprocal is irreducible too, with constant term one and leading coefficient $a$. Thus no numerator factor divides the denominator.

Moreover, factoring $P_S^+/z$ recovers the multiset of $F_D$. Writing $F_D^{\ast}=P_D^-+aP_D^+$ shows that $F_D-aF_D^{\ast}=(1-a^2)P_D^+$. Induction recovers every child subtree and hence $S$.

If the second factor in the exchange identity vanishes, the reduced fractions $P_A^+/P_A^-$ and $P_B^+/P_B^-$ agree. Both denominators have constant term one, so the numerators agree and $A,B$ are rooted-isomorphic. If the first factor vanishes, an automorphism of $H$ takes $u$ to $v$. It can be chosen to interchange them. Root $H$ at its center, subdividing a central edge if necessary. The automorphism fixes the last common ancestor of $u,v$ because it preserves depth and takes the path to $u$ onto the path to $v$. Swap the two relevant child branches using the induced isomorphism and its inverse. Undo the subdivision if necessary.

Thus $X_T=X_{T'}$ implies $T\cong T'$. Krasikov [4] characterized the same alternatives for exchanges that give isomorphic trees.

## A finite three-site test

Take three distinct rooted tree types $L_1,L_2,L_3$ of order $k$. Join their roots $r_i$ by one edge each to a new vertex to form $H$. For each permutation $\sigma$, identify every $r_i$ in the host with $r_{\sigma(i)}$ in a separate fresh copy of $H$. The order is $3k+1+3(3k)=12k+1$.

Enumerate rooted trees recursively as multisets of child types with total order $k-1$. Take each unordered triple of distinct types and all six permutations. Two integer evaluations separate every tested tree at each order.

| Order | Trees | Distinct $Z(3,2)$ | Distinct $X(2,3,5,0,\ldots)$ |
|---:|---:|---:|---:|
| 49 | 24 | 24 | 24 |
| 61 | 504 | 504 | 504 |
| 73 | 6,840 | 6,840 | 6,840 |
| 85 | 103,776 | 103,776 | 103,776 |

The first evaluation uses the rooted products above at $z=3,a=2$. For the second, store three sums $C_i(S)$ conditioned on root color $i$. With $(w_1,w_2,w_3)=(2,3,5)$ the rule is $C_i(S)=w_i\prod_D\sum_{j\ne i} C_j(D)$.

For a close pair, take the four-vertex star rooted at its center, the four-vertex path rooted at an inner vertex, and the star rooted at a leaf, in that order. The permutations $(123)$ and $(132)$ give equal partition counts for zero through three deleted edges. Enumerating four deleted edges gives 208 and 207 occurrences, respectively, of $(33,11,3,1,1)$.

The finite checks use exact integer arithmetic. Neither the argument nor the computation is formalized in Lean. OpenAI Codex assisted with the argument and search.

## References

1. R. P. Stanley. [A symmetric function generalization of the chromatic polynomial of a graph](https://math.mit.edu/~rstan/pubs/pubfiles/100.pdf). *Advances in Mathematics* **111** (1995), 166–194, Theorem 2.5 and p. 170.
2. S. Heil and C. Ji. [On an algorithm for comparing the chromatic symmetric functions of trees](https://ajc.maths.uq.edu.au/pdf/75/ajc_v75_p210.pdf). *Australasian Journal of Combinatorics* **75** (2019), 210–222.
3. H.-F. Law. [Trees and graphs: congestion, polynomials and reconstruction](https://doi.org/10.5287/ora-xq7ybbmz9). DPhil thesis, University of Oxford (2011), Chapter 4, Theorem 4.8, joint work with A. Scott.
4. I. Krasikov. [Interchanging branches and similarity in a tree](https://doi.org/10.1007/BF01788141). *Graphs and Combinatorics* **7** (1991), 165–175.
