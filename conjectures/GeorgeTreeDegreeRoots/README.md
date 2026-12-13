# Proof of George’s Conjecture 1 on nonreal degree roots of trees in the unit disk

Every nonreal zero of the degree polynomial of a finite tree has modulus strictly greater than one. George [1] conjectured exclusion from the open unit disk and proved it for trees with sufficiently few or sufficiently many vertices of degree two. Dividing by $z^2$ before taking imaginary parts removes those vertices from the argument altogether.

## The closed unit disk

Let $a_j$ be the number of vertices of degree $j$ in a finite tree $T$. Its degree polynomial is

$$
D_T(z)=\sum_{v\in V(T)} z^{\deg(v)}=\sum_{j\ge0}a_jz^j.
$$

For a single vertex $D_T=1$. Otherwise $a_0=0$, and summing degrees gives $\sum_j j a_j=2(|V(T)|-1)$. Rearranging yields the leaf identity

$$
a_1=2+\sum_{j\ge3}(j-2)a_j.
$$

Suppose $D_T(z)=0$ and $0<|z|\le1$. Division by $z^2$ leaves the leaf term $a_1/z$, the real constant $a_2$ and the higher powers $a_jz^{j-2}$. To bound their imaginary parts, observe that for $m\ge1$,

$$
|z^m-\bar z^m|\le |z-\bar z|\sum_{\ell=0}^{m-1}|z|^{m-1}\le m|z-\bar z|.
$$

Thus $|\operatorname{Im}(z^m)|\le m|\operatorname{Im}z|$. Since $\operatorname{Im}(1/z)=-\operatorname{Im}z/|z|^2$, cancellation of the imaginary parts requires

$$
\frac{a_1}{|z|^2}|\operatorname{Im}z|
\le \sum_{j\ge3}(j-2)a_j|\operatorname{Im}z|
=(a_1-2)|\operatorname{Im}z|.
$$

The leaf term is too large unless $\operatorname{Im}z=0$. This also holds at $z=0$.

Consequently the degree roots of all finite trees together miss the nonempty open set $\lbrace z: |z|<1,\ \operatorname{Im}z>0\rbrace$. They are not dense in the complex plane. This contrasts with the density result for unrestricted finite simple graphs discussed in [2].

Lean verifies the closed-disk conclusion using the tree edge count and degree sum, and derives both assertions of George’s conjecture. OpenAI Codex assisted with the argument and formal proof.

## References

1. I. C. George. [On the degree polynomial of graphs](https://dalspaceb.library.dal.ca/server/api/core/bitstreams/b38bd694-b1b7-4993-a49f-b0d2dc04cc0b/content). Thesis, Dalhousie University (2023), §3.4.1, Proposition 3.22 and Conjecture 1.
2. J. I. Brown and I. C. George. [On the roots of degree polynomials](https://ajc.maths.uq.edu.au/pdf/92/ajc_v92_p164.pdf). *Australasian Journal of Combinatorics* **92** (2025), 164–183, §§1 and 4.
