# Proof of Billey, Fahrbach and Talmage’s Conjecture 6.4 on the complex zeros of peak polynomials

**Abstract.** If the last peak is $m$, every complex zero of the peak polynomial lies in the disk $|z|\le m$ and in the half-plane $\operatorname{Re}z\ge-3$. Both bounds are sharp. For the disk, a change of Newton center converts concavity into a sign condition. For the half-plane, the gap before the last peak determines which of two binomial bases makes the leading term dominant.

## Peak polynomials

A peak is an interior position $i$ with $\pi_{i-1}<\pi_i>\pi_{i+1}$. A finite set $S$ of positions is admissible if all its entries are at least two and no two are consecutive. For $n>\max S$, the number of permutations of $[n]$ with peak set exactly $S$ is $2^{n-|S|-1}p_S(n)$.

**Theorem (Billey, Fahrbach and Talmage, Conjectures 1.6 and 6.4).** For nonempty admissible $S$ with $m=\max S$,

$$
p_S(z)=0\quad\Longrightarrow\quad |z|\le m,\qquad\operatorname{Re}z\ge-3.
$$

The last peak $m$ itself is a root. The set $\lbrace2,4\rbrace$ has polynomial $\binom z3-2(z-2)$, vanishing at $-3$.

We use two results about the normalization above. First, by Billey, Burdzy and Sagan, if $A=S\setminus\lbrace m\rbrace$, then

$$
p_S(z)=p_A(m-1)\binom z{m-1}-2p_A(z)-p_{A\cup\lbrace m-1\rbrace}(z). \tag{1}
$$

Here $p_\varnothing=1$ and an inadmissible index gives zero. Second, Li's theorem states that for $P=p_S$ the backward differences $h_j=\nabla^j P(m)$, where $\nabla P(x)=P(x)-P(x-1)$, form a symmetric concave sequence with endpoints $h_0=h_m=0$ and $h_1=h_{m-1}>0$. The degree is $m-1$.

## The disk

Expand at $n=m-2$ in the backward Newton basis

$$
P(z)=\sum_{j=0}^{n+1}b_j R_j(z),\qquad R_j(z)=\binom{z-n+j-1}j.
$$

Here $b_j=\nabla^jP(m-2)=h_j-2h_{j+1}+h_{j+2}$, taking differences above the degree to be zero. Thus $b_j\le0$ for $j\le n$, while $b_{n+1}>0$. Since $R_j(m)=j+1$, at $m$ the leading term exactly balances the absolute values of all others.

If $|z|>m$, then $|z-n+j|>j+2$ for $0\le j\le n$. The ratio of consecutive values of $|R_j(z)|/(j+1)$ is $|z-n+j|/(j+2)>1$. The leading term now strictly dominates the sum of the other magnitudes.

## Two weights for the half-plane

Put $D_j=\binom{j+2}2$, $W_j=\binom{j+3}3=\sum_{i=0}^jD_i$. If $\operatorname{Re}z<-3$, then both sequences

$$
\frac{|\binom zj|}{D_j},\qquad
\frac{|\binom{z-1}j|}{W_j}
$$

increase strictly, by taking consecutive ratios. In either basis it therefore suffices that the absolute leading coefficient times its weight be at least the sum of all lower weighted absolute coefficients.

For a nonempty prefix $A$ with last peak $a$, write $f=p_A$ and $M=\nabla^{a-1}f(a)$. Then $f(a)=0$, $f$ is nondecreasing on the integers from $a$ onward, and $f(a+1)\ge(a-1)M$. Indeed in the rising expansion at $a$ the basis terms $\binom{x-a+j-1}j$ are nondecreasing there and equal one at $a+1$. Each coefficient of orders 1 through $a-1$ is at least $M$ by symmetry and concavity.

Let $U(f)$ be the sum of absolute coefficients in the basis $\binom zj$, weighted by $D_j$. Let $V(f)$ be the analogous sum in the basis $\binom{z-1}j$, weighted by $W_j$, **excluding** the leading term. We maintain

$$
U(f)\le(W_{a-1}+1)M,\qquad V(f)\le2W_{a-1}M. \tag{2}
$$

For a singleton, $f(z)=\binom{z-1}{a-1}-1$ by (1), so $M=1$, $V(f)=1$ and the leading term dominates in the shifted basis. Expanding $\binom{z-1}{a-1}$ as an alternating sum of $\binom zj$ gives the first bound.

## Appending a peak

Let $m\ge a+2$, $r=m-1$, $F=f(r)>0$, and let $e$ be 1 for even $m-a$ and zero otherwise. Iterating (1) gives the new polynomial

$$
P(z)=-2e f(z)+\sum_{i=a+1}^r(-1)^{r-i}f(i)\binom zi.
$$

The leading coefficient in either basis is $F$. Pascal's identity gives the shifted form

$$
P(z)=F\binom{z-1}r-2e f(z)+
\sum_{j=a}^{r-1}(-1)^{r-1-j}(f(j+1)-f(j))\binom{z-1}j.
$$

To propagate (2), note the elementary inequalities

$$
2(W_{a-1}+1)\le(a-1)\min(W_a,D_{a+1}),\qquad
6W_{a-1}\le(a-1)W_{a+1}\quad(a\ge3\text{ for the latter}).
$$

They follow by inserting the binomial expressions and expanding in $a-2$ and $a-3$ respectively. Since $F\ge(a-1)M$, the ordinary expansion gives $U(P)\le2U(f)+(W_r-W_a)F\le W_rF$. For the shifted expansion the old part costs at most $2(V(f)+W_{a-1}M)\le W_rF$. At $a=2$ this follows directly from $V(f)=M=1$. The difference sum costs at most $W_{r-1}F$ by telescoping, giving $V(P)\le2W_rF$ as required.

It remains to prove dominance at this step. If $m-a=2$, the ordinary expansion has only the leading term and $-2f$. The first elementary inequality gives $2U(f)\le D_{a+1}F$. For larger gaps, subtracting the weight of the shifted difference sum from the leading weight leaves, by summation by parts,

$$
W_rF-\sum_{j=a}^{r-1}W_j(f(j+1)-f(j))=
\sum_{i=a+1}^r D_i f(i).
$$

For odd gaps there is no old part. For even gaps of at least four the right side is at least $3D_{a+1}f(a+1)$, which covers $2(V(f)+W_{a-1}M)$ by (2) and the first elementary inequality. Thus the leading weight suffices in every case. Strict growth of the normalized magnitudes excludes a zero in the open half-plane, completing the proof.

**Formal verification.** Lean proves both bounds for every nonempty admissible set. Its half-plane induction bounds the values of the expansions by the same weighted estimates. The coefficient argument adapts Li's MIT-licensed Lean proof. OpenAI Codex assisted with the root bounds and formalization.

## References

1. S. Billey, K. Burdzy and B. E. Sagan, [Permutations with Given Peak Set](https://cs.uwaterloo.ca/journals/JIS/VOL16/Billey/billey2.html), *Journal of Integer Sequences* **16** (2013), article 13.6.1.
2. A. C. Li, [Reflected Newton Transforms and Concavity of Peak-polynomial Coefficients](https://doi.org/10.2139/ssrn.7435858), preprint (2026). [Archived Lean proof](https://doi.org/10.5281/zenodo.22661864).
3. S. Billey, M. Fahrbach and A. Talmage, [Coefficients and roots of peak polynomials](https://doi.org/10.1080/10586458.2015.1051193), *Experimental Mathematics* **25** (2016), 165–175, Conjectures 1.6 and 6.4.
