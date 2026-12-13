# Proof of Ascoli et al.’s Conjecture 1.6 on product-dominant subsets of generalized dihedral groups

**Abstract.** In every nonabelian finite generalized dihedral group, more subsets have a surplus of products than have a surplus of quotients. The reason is that each involution is relatively easy to omit as a quotient, whereas only central elements are comparably easy to omit as products. A second moment bound controls the overlap between the events that different involutions are missing.

## Statement

Let $H$ be a finite abelian group of order $n$ with an element of order at least three. Form $G=H\rtimes C_2$ with the inversion action. For $A\subseteq G$, put

$$
AA=\lbrace xy:x,y\in A\rbrace,\qquad
AA^{-1}=\lbrace xy^{-1}:x,y\in A\rbrace.
$$

Let $W$ count the subsets with $|AA|>|AA^{-1}|$ and $L$ those with $|AA|<|AA^{-1}|$.

**Theorem.** We have $W>L$. For $n\ge128$ we also have

$$
(3n-4)L\le(n+2)W.
$$

This proves Conjecture 1.6 of Ascoli et al., including the bases $C_2^r\times C_3$. Conjecture 1.7 asks a separate question at fixed cardinality. Miller and Vissuet posed the cyclic case of the aggregate comparison. Amit et al. proved that case by relating moments to independent sets in graphs. We use this correspondence for a count restricted to involutions.

## Counting omissions

Write $z=|H[2]|$, where $H[2]$ is the kernel of doubling. It is a proper subgroup, so $z\le n/2$. These rotations are exactly the central elements. Every reflection is an involution, giving $t=n+z-1$ involutions in all.

For each $A$, let $p(A)$ count the missing products and $w(A)$ the involutions missing as quotients. Put $P=\sum_A p(A)$, $F=\sum_A w(A)$ and $D=\sum_A w(A)^2$. The sign of the product surplus is at least $\mathbf1_{w(A)>0}-p(A)$. Indeed, one missing quotient suffices when all products occur, and each missing product can lower the sign by at most one. Cauchy–Schwarz on the support of $w$ now gives

$$
W-L\ge F^2/D-P.
$$

For a fixed involution $g$, omitting $g$ as a quotient means choosing at most one vertex from each pair $\lbrace x,gx\rbrace$. Thus $F=t3^n$. For distinct involutions $g,h$ the matchings combine into cycles of length $2\operatorname{ord}(gh)$, since a pair of alternating steps multiplies by $gh$ or its inverse.

The polynomial counting independent sets of a cycle by cardinality is $C_k(s)$, where

$$
C_0=2,\quad C_1=1,\quad C_{k+2}=C_{k+1}+sC_k.
$$

Indeed, this is the trace of the $k$-th power of the two-state transition matrix with rows $(1,s)$ and $(1,0)$, which forbids consecutive selections. It includes loops and doubled edges. For $k\ge3$, $C_k(1)\le7^{k/4}$ by induction from $4,7$ using $1+7^{1/4}\le\sqrt7$. Thus a pair of distinct involutions is missing for at most $7^{n/2}$ sets.

To omit the product $g$, avoid adjacent vertices in each cycle of $x\mapsto x^{-1}g$. Its square is conjugation by $g^{-1}$. Consequently, all vertices of cycles of length one or two lie in the centralizer of $g$. Each such vertex costs at most $\sqrt3$ choices. For noncentral $g$ at least $n$ vertices lie on longer cycles, each contributing at most $7^{1/4}$ in the same geometric mean sense.

## The estimates for large groups

With $q=7/9$ these counts give

$$
D/3^n\le t+t(t-1)q^{n/2},\qquad
P/3^n\le z+(2n-z)q^{n/4}.
$$

For $n\ge32$, $q^{n/4}\le17/125$ and $(3n/2)q^{n/2}\le9/10$, by substitution at 32 and comparison of successive terms. Since $t\le3n/2$, we have $D\le1.9t3^n$. Substituting $z\le n/2$ in the difference gives

$$
1.9\left(z+(2n-z)\frac{17}{125}\right)<n+z-1=t.
$$

Hence $F^2>DP$. For $n\ge128$, both $2nq^{n/4}$ and $(3n/2)^2q^{n/2}$ are at most one, again by successive ratios. This gives

$$
(W-L)/3^n\ge t^2/(t+1)-(z+1)\ge n-3.
$$

Every quotient-dominant set misses a product, so $L\le P\le(n+2)3^n/2$. Elimination of $3^n$ proves the second assertion.

## The remaining bases

For clarity, the following is a reproducible finite calculation. Enumerate nondecreasing lists of prime powers with product less than 32, retaining those with at least one entry greater than two. By the structure theorem for finite abelian groups the resulting 43 products of cyclic groups suffice.

Use polynomials for $F,D,P$, weighting each subset by $s^{|A|}$. Start $F$ at $t(1+2s)^n$. For $P$, sum over $g\in G$ the products of $C_k$ over the cycle lengths of $x\mapsto x^{-1}g$. For $n\le16$, cancel any label missing on both sides before counting. This preserves the surplus. Subtract the following polynomial for each label from $P$, and also from $F$ if the label is an involution.

* A reflection missing as a product is automatically missing as a quotient, since a mixed quotient is also a mixed product. Use its entire missing-product polynomial.
* For a rotation $a$, separately count the rotation and reflection parts of $A$. Sum $s^{|B|}$ over $B\subseteq H$ with no $x,y\in B$ satisfying $x+y=a$, $x-y=a$ or $y-x=a$, allowing $x=y$. Multiply by the cycle polynomial product for translation by $a$ on $H$. These are exactly the exclusions from rotation pairs and reflection pairs, respectively.

An upper bound for $D$ is the adjusted $F$ plus the sum of $C_k^{2n/k}$ over ordered distinct involutions $g,h$, with $k=2\operatorname{ord}(gh)$. Here the off-diagonal terms may retain all pairs before cancellation. For each degree $m$, add

$$
\max\left(-\binom{2n}{m},\thinspace \left\lceil F_m^2/D_m\right\rceil-P_m\right),
$$

taking the quotient as zero when $D_m=0$. In the following ranges replace this estimate by the sum of the actual signs over the indicated subsets.

| Base | Sizes | Signed sum |
| --- | --- | ---: |
| $C_6$ | 0–3 | 144 |
| $C_2\times C_4$ | 0–5 | 2,928 |
| $C_2\times C_6$ | 0–4 | 7,320 |

The least total lower bound is two, at $C_4$. This completes the comparison.

**Formal verification.** Lean checks the moment estimates, the reduction and finite counts, the strict comparison and the quantitative bound. Discovered using GPT-6.2 Astra.

## References

1. R. Ascoli, J. Cheigh, G. Z. Dantas e Moura, R. Jeong, A. Keisling, A. Lilly, S. J. Miller, P. Ngamlamai and M. Phang, [Sum and Difference Sets in Generalized Dihedral Groups](https://arxiv.org/abs/2210.00669), 2022, Conjectures 1.6–1.7. [Published chapter](https://doi.org/10.1007/978-3-032-08549-8_1).
2. Y. Amit, L. Chen, C. Housholder, J. Im, J. Khan, S. J. Miller, M. Palomares and D. Pradhan, [Product and Quotient Set Dominance in Finite Groups](https://arxiv.org/abs/2610.12912), 2026, Theorems 1.5 and 6.2.
3. S. J. Miller and K. Vissuet, [Most subsets are balanced in finite groups](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/MillerVissuet_CANT2011_MSTDFiniteGroups_FinalVersion.pdf), in M. B. Nathanson (ed.), *Combinatorial and Additive Number Theory*, Springer (2014), 147–157.
