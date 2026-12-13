# Proof of Kölbl’s Conjecture 3 on canonical-line Ehrhart roots of reflexive polytopes with unimodal numerators

**Abstract.** Among reflexive polytopes with unimodal Ehrhart numerator, the standard reflexive simplex maximizes the span of the roots on $\operatorname{Re}z=-1/2$. A summation by parts proves the comparison in every dimension. It requires only a prescribed position of the peak, even for nonsymmetric numerators.

## The comparison

For a lattice polytope $P$ of dimension $d$, the Ehrhart polynomial counts the lattice points of $nP$ at nonnegative integers $n$. Write

$$
E_h(z)=\sum_{j=0}^d h_j\binom{z+d-j}{d}.
$$

Here the $h_j$ are the coefficients of the Ehrhart numerator, defined by

$$
\sum_{n\ge0} E_h(n)t^n=\frac{\sum_{j=0}^d h_j t^j}{(1-t)^{d+1}}.
$$

Expanding the denominator gives the binomial formula above. The numerator coefficients are nonnegative integers with $h_0=1$. A reflexive polytope contains the origin in its interior and has a lattice polar. Its numerator is symmetric. The standard reflexive simplex with vertices $e_1,\ldots,e_d,-\sum_i e_i$ has all numerator coefficients one [1]. Bey, Henk and Wills [2] studied its roots. Braun and Develin [3, Theorem 2.2] give the canonical-line property and the asymptotic height of the outermost roots.

Let $I(h)$ denote the real convex hull in $\mathbb C$ of those zeros of $E_h$ on the canonical line $\operatorname{Re}z=-1/2$. Kölbl [1, Conjecture 3] asked for the following inclusion in the reflexive unimodal case, having verified the comparison through dimension nine.

**Theorem.** Suppose $h_0,\ldots,h_d$ are nonnegative integers, $h_0>0$, and the sequence increases weakly up to index $\lfloor d/2\rfloor$ and decreases weakly thereafter. Then $I(h)\subseteq I(\mathbf1)$.

## The phase of a product

For $d\ge2$ put $D=d+1$. Let $T>0$ solve

$$
\sum_{r=0}^{d}\arctan\frac{r+1/2}{T}=\pi.
$$

The sum decreases continuously from $D\pi/2$ to zero. For $z=-1/2+iy$ with $y>0$, set

$$
C_j=\prod_{r=0}^{D-1}(z+r+1-j),\qquad
\phi_j=\sum_{r=0}^{D-1}\arctan\frac{r+1/2-j}{y}.
$$

Each factor has argument $\pi/2$ minus the corresponding arctangent. Thus $C_j/i^d$ has argument $\pi/2-\phi_j$ modulo $2\pi$, and real part $|C_j|\sin\phi_j$.

The angles decrease with $j$. Reversing the factors gives $\phi_{D-j}=-\phi_j$. When $y>T$, all lie strictly between $-\pi$ and $\pi$. Consequently the real part just computed is nonnegative for $j\le D/2$ and nonpositive for $j\ge D/2$. At $j=0$ it is strictly positive.

## Matching the signs

Consecutive products share $d$ factors, so $C_j-C_{j+1}=D!\binom{z+d-j}{d}$. Summation by parts gives

$$
D!E_h(z)=h_0 C_0+\sum_{j=1}^d(h_j-h_{j-1})C_j-h_d C_D.
$$

After division by $i^d$ every term has nonnegative real part by the peak hypothesis. If $d$ is odd, the middle product has real part zero after division. The first term has strictly positive real part, excluding roots above $T$.

At $y=T$ the endpoint products have equal moduli by reversal and their arguments differ by $2\pi$. Hence $C_0=C_D$, so the all-ones polynomial vanishes there by telescoping. Conjugation gives the lower endpoint and excludes roots below it. The segment between these two roots contains $I(h)$.

In dimension one any root is real and the all-ones polynomial vanishes at $-1/2$. In dimension zero both spans are empty.

**Formal verification.** Lean proves the inclusion for coefficient sequences and applies it to the counting identity at all dilations. The dilation at zero supplies $h_0=1$. The simplex is represented by its explicit all-ones formula. Discovered using GPT-6.2 Astra.

## References

1. M. Kölbl. [Properties of Ehrhart polynomials whose roots lie on the canonical line](https://math.colgate.edu/~integers/z68/z68.pdf). *Integers* **25** (2025), #A68, Proposition 4 and Conjecture 3.
2. C. Bey, M. Henk and J. M. Wills. [Notes on the roots of Ehrhart polynomials](https://doi.org/10.1007/s00454-007-1330-y). *Discrete & Computational Geometry* **38** (2007), 81–98.
3. B. Braun and M. Develin. [Ehrhart polynomial roots and Stanley’s non-negativity theorem](https://arxiv.org/abs/math/0610399). arXiv:math/0610399, Theorem 2.2.
