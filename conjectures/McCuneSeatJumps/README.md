# Disproof of McCune’s Conjecture 1 on Alabama-paradox probabilities

For three states with uniformly distributed population shares, we give the exact probability that some state loses a seat when Hamilton’s method enlarges the house by $k$ seats. The probability can increase between consecutive positive values for both odd and even house sizes, contrary to McCune’s Conjecture 1 [1].

## The formula and its consequences

Draw $(p_1,p_2)$ uniformly from the open triangle $p_1,p_2>0$, $p_1+p_2<1$, and set $p_3=1-p_1-p_2$. At house size $H$, allocate $\lfloor Hp_i\rfloor$ seats to each state and give the remaining seats to the largest fractional remainders, one per state. Let $p_k(H)$ be the probability that at least one allocation decreases when the house grows from $H$ to $M=H+k$. At a tie we count a loss if some pair of legal allocations gives one. Ties lie on finitely many lines and have probability zero.

**Theorem.** For positive integers $H,k$, write $g=\gcd(H,k)$ and $t_\ell=\max(0,H+2k-3k\ell)/g$. Then

$$
p_k(H)=\frac{g^3}{3H^2M^2}\sum_{\ell=1}^H(t_\ell^3-t_\ell).
$$

The $t_\ell$ are nonincreasing nonnegative integers. Thus the probability is positive precisely when $H-k\ge2g$. For $k<H$ we have $g=\gcd(H,H-k)$, so this is equivalent to $k<H$ and $H-k\nmid H$. For $H\ge3$ the largest jump giving positive probability is $H$ minus the least positive nondivisor of $H$, since $H-1$ is already a nondivisor.

McCune [1] derived the one-seat probability and proved that the largest possible jump is at most $H-2$ for $H\ge3$, with equality for odd $H$. He conjectured that $p_k(H)$ is nonincreasing in $k$ for odd $H$. For even $H$ the conjecture predicts a decrease to zero at $H/2$, a positive value at $H/2+1$ and another decrease through the last positive jump. Lean interprets both decreases as strict. The examples below also rule out weak decrease. The formula gives

$$
p_9(27)=\frac1{648}<\frac{544}{332667}=p_{10}(27),\qquad
p_{10}(30)=\frac1{720}<\frac{38}{25215}=p_{11}(30).
$$

Even the proposed even-house tail can rise from zero, since $p_{12}(16)=0<p_{13}(16)$.

## Loss regions are rectangles

For an allocation $a$ totaling $H$, write $e_i=Hp_i-a_i$. Off the tie lines, Hamilton’s rule is equivalent to all pairwise differences of these errors having absolute value less than one. Indeed, an extra seat subtracts one from a winning remainder, giving the stated span. Conversely, the errors sum to zero, so such a span puts every allocation at a floor or ceiling and every rounded-up remainder above every rounded-down one.

Each error lies strictly between $-2/3$ and $2/3$, by comparison with the other two. If a state loses, its error rises by at least one. Hence it loses exactly one seat and its new error exceeds $1/3$. Two such states would force the third error below $-2/3$. The loser is unique.

Fix a loser $i$ dropping from $\ell$ to $\ell-1$. For each other state let $A,B$ be its old and new counts and $s$ its share minus $p_i$. The old error difference is less than one and the new one greater than minus one, giving

$$
\frac{B-\ell}{M}<s<\frac{A+1-\ell}{H}.
$$

The two share differences serve as coordinates on the population plane. The interval width multiplied by $HM$ is

$$
w(A,B)=H(A+1-B)+k(A+1-\ell).
$$

As the allocations total $H$ and $M$, the two width numerators sum to $W=H+2k-3k\ell<H$. If both are positive, both are less than $H$. Thus throughout each interval

$$
0<Hs-A+\ell<1,\qquad 0<B-\ell+1-Ms<1.
$$

Indeed the width is less than $1/M\le1/H$. All old error differences from the loser are therefore in $(0,1)$ and all new ones in $(-1,0)$. This gives the required span at both sizes.

## Which rectangles contribute?

Fix $\ell$ with $W>0$ and let the two other old counts be $A$ and $C=H-\ell-A$. A positive width numerator must equal the least nonnegative residue $r$ of $k(A+1-\ell)$ modulo $H$. It must satisfy $0<r<W$. Conversely, given this condition, the corresponding residue for $C$ is $W-r$, since the two residues sum to $W$ modulo $H$.

Both $A,C$ must then be at least $\ell$. Indeed for $A<\ell$ the residue is zero or at least $H-k(\ell-1)\ge W$, and similarly for $C$. The required new count is uniquely

$$
B=A+1+\left\lfloor\frac{k(A+1-\ell)}H\right\rfloor,
$$

and similarly for $C$. The widths sum to $W$, so these counts with $\ell-1$ total $M$. All old counts are positive, and the old errors exceed $-2/3$, so the whole rectangle has positive shares. Distinct allocations or losers give disjoint interiors.

Extend $A=0,\ldots,H-\ell$ to $0,\ldots,H-1$. For an added term put $d=H-A+\ell-1$. Then $1\le d\le3\ell-2$ and $kd<H$ since $W>0$. The residue $H-kd\ge W$ contributes nothing. Over the full range each multiple of $g$ below $H$ occurs $g$ times. The sum of the width products is consequently

$$
g^3\sum_{j=0}^{t_\ell}j(t_\ell-j)=\frac{g^3}{6}(t_\ell^3-t_\ell).
$$

This is also zero when $W\le0$. Divide by $H^2M^2$ to obtain area in the two difference coordinates. For loser 3 the two differences are $2p_1+p_2-1$ and $p_1+2p_2-1$, so the change of coordinates has determinant three. Relabelling the states preserves its absolute value. The triangle has probability density two, and there are three choices of loser. Multiplying by $2\cdot3/3$ gives the formula.

Lean checks the area calculation including the treatment of ties, the support, the maximum jump and the rational reversals. Discovered using GPT-6.2 Astra.

## Reference

1. D. McCune. [A geometric view of some apportionment paradoxes, revisited](https://arxiv.org/abs/2610.40682v1). arXiv:2610.40682v1 (2026), Theorem 1, Proposition 1 and Conjecture 1.
