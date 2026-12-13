# Proof of Cilleruelo, Serra and Wötzel’s conjecture on the maximum size of Sidon set systems

**Abstract.** For every fixed $k\ge3$, the largest Sidon system of $k$-subsets of $[1,n]$ has size $\binom{n-1}{k-1}+O_k(n^{k-2})$. The construction starts with one representative of each translation class. After discarding a lower-order number of classes, each remaining class participates in only boundedly many nontrivial sumset equalities. We choose translations that break all these equalities at once.

## The extremal problem

Put $A+B=\lbrace a+b:a\in A,\ b\in B\rbrace$. A family is **Sidon** if $A+B$ determines its unordered pair of summands, allowing $A=B$. Let $F_k(n)$ be the maximum size of such a family of $k$-element subsets of the first $n$ positive integers.

Cilleruelo, Serra and Wötzel proved the upper bound $U_k(n)=\binom{n-1}{k-1}+n-k$ and conjectured that $F_k(n)/U_k(n)\to1$ for each fixed $k\ge2$. They settled $k=2,3$.

**Theorem.** For $n\ge2$, $F_2(n)=2n-3$. For every fixed $k\ge3$ and all sufficiently large $n$,

$$
0\le U_k(n)-F_k(n)\le C_k n^{k-2}.
$$

This proves the conjectured limit. In particular $F_4(n)=n^3/6+O(n^2)$. Wötzel announced a stronger assertion about arbitrary translations and later withdrew the preprint. The choice of translations is essential to the proof below.

## Shapes and collisions

The **shape** of a set is its translate with minimum zero. There are $\binom{n-1}{k-1}$ possible shapes. Within each shape class of a Sidon family, record the positive shifts from the leftmost member to the others. No shift $d$ can occur in two classes, since $(A+d)+B=A+(B+d)$. All shifts are at most $n-k$, giving the upper bound.

For pairs, take all pairs touching 1 or $n$. The sumset, after subtracting its minimum, has the form $\lbrace0,a,b,a+b\rbrace$, which recovers the two gaps $a,b$ with multiplicity. A pair of gap $a$ can move from the left endpoint to the right by $n-1-a$. Thus the sumset minimum minus two is a subset sum of the two shifts. It determines which pairs moved, up to swapping equal gaps or moving by zero. This gives $2n-3$ pairs.

Fix $k\ge3$. A collision $A+B=C+D$ of shapes is trivial if the unordered pairs agree. List each shape in increasing order. For every entry sum on each side choose a matching entry sum on the other side. There are only finitely many such patterns for fixed $k$. A pattern imposes homogeneous linear equations on the $4(k-1)$ noninitial entries. Let $V$ be the rational solution space. In $V^{\ast}$ the coordinate functionals, together with the initial zeros, form four figures with the same sumset equality.

If a row of noninitial functionals is dependent, its numerical shape satisfies a fixed nonzero linear equation. Fixing all but one coordinate leaves at most one choice for that coordinate. Discarding these shapes for every pattern and row costs $O_k(n^{k-2})$. Each figure in a surviving collision is now the vertex set of a simplex of dimension $k-1$.

## Detecting directions from maxima

For a finite nonempty figure $A$ let $U_A$ span its differences and set $h_A(q)=\max_{a\in A}q(a)$ for an affine form $q$.

**Lemma.** If $A$ is affinely independent and $h_A$ is a linear combination of three other support functions, then $U_A$ is contained in one of the three corresponding direction spaces.

**Proof.** Otherwise choose $v\in U_A$ outside all three spaces, since finitely many proper subspaces cannot cover a rational vector space. For each competing figure choose an affine form $f_i$ vanishing on that figure with linear part positive on $v$. Write $f_I=\sum_{i\in I}f_i$. Pairing subsets that differ at $i$ cancels the contribution of competitor $i$, so for every $q$,

$$
\sum_{I\subseteq\lbrace1,2,3\rbrace}(-1)^{|I|} h_A(q+f_I)=0.
$$

Each nonempty $I$ gives a positive spread of values on $A$, since the linear part of $f_I$ is positive on $v$. Choose $\delta>0$ no larger than any of these spreads. By affine independence, for each $J\subseteq A$ there is a form $q_J$ taking value $\delta$ on $J$ and zero elsewhere on $A$.

Sum the identity at $q_J$ with signs $(-1)^{|J|}$. For nonempty $I$, toggling a lowest vertex of $f_I$ in $J$ leaves the maximum unchanged, so its terms cancel. For $I=\varnothing$ the maximum is $\delta$ for every nonempty $J$ and zero otherwise, giving $-\delta$. This contradiction proves the lemma.

## Rigidity of a collision

We use the same letters for the four figures. Their support functions satisfy $h_A+h_B=h_C+h_D$. Suppose first that $U_A\ne U_B$. All four spaces have the same dimension, so the lemma gives $U_A=U_C$ and $U_B=U_D$ after exchanging $C,D$ if necessary.

Choose a linear form constant on $B,D$ and varying on $A,C$. Denote the maximizing and minimizing faces of the latter figures by superscripts $+$ and $-$. Adding a sufficiently large positive or negative multiple of this form to any probe selects the corresponding faces. The leading terms cancel by the support identity, leaving

$$
h_A-h_C=h_{A^+}-h_{C^+}=h_{A^-}-h_{C^-}.
$$

Let $X,Y,Z,W$ be the directions of $A^+,A^-,C^+,C^-$ respectively. Disjoint faces of a simplex have independent direction spaces, so $X\cap Y=Z\cap W=0$. The last equality gives $E=X+W=Y+Z$, since a linear form has zero width on a sum exactly when it vanishes on both direction spaces. With lower-case letters denoting dimensions,

$$
\max(x+y,z+w)\le\dim E\le\min(x+w,y+z).
$$

Both pairs of bounds have the same sum, so all four are equal. Thus $x=z$, $y=w$ and $X\cap W=Y\cap Z=0$. Applying the lemma to the four faces gives $X=Z$ and $Y=W$.

It follows that $h_A-h_C$ is linear on linear probes. Indeed, for the top faces subtract a chosen vertex from each. Their support difference then depends only on the restriction of the probe to $X$, apart from a linear term. The bottom faces give the same description with $Y$. Decompose each probe linearly as a sum of one vanishing on $X$ and one vanishing on $Y$, possible since $X\cap Y=0$. In the top-face expression the first summand contributes only a linear term, and on the second summand the bottom-face expression is linear too.

A linear support difference means that the convex hulls are translates. All points are vertices, so $A,C$ are translates, as are $B,D$. Evaluating at the numerical solution gives translates of shapes with minimum zero, hence identical shapes. The collision is trivial.

Consequently every nontrivial collision has $U_A=U_B$, and the lemma also forces $U_C=U_D=U_A$ (apply the preceding argument to the other side if $U_C\ne U_D$). Each figure contains zero, and all coordinates together span $V^{\ast}$. Thus any one row spans $V^{\ast}$ and its numerical values determine the whole solution.

## Separating the survivors

Join two distinct surviving shapes if they occur together in a nontrivial collision. Once one shape, its row and a pattern are fixed, all other rows are determined. The graph therefore has maximum degree at most some $D=D(k)$. Color it greedily with colors $0,\ldots,D$, and translate a shape of color $j$ by $3^j$. Reserve space for these translations by starting with shapes of maximum at most $n-3^D$. This costs only another $O_k(n^{k-2})$ shapes.

Equal translated sumsets have equal minima. Base-three digits recover the unordered pair of colors from this minimum, even when the colors coincide. Subtracting the minimum recovers a collision of shapes. In any nontrivial collision distinct shapes have distinct colors, so the color pair identifies the summands, a contradiction. We have obtained a Sidon family of the asserted size.

**Formal verification.** Lean proves the exact pair case, the limit for each fixed $k\ge2$ and the deficit estimate for $k\ge3$. AI agents assisted with the construction and its mathematical and formal proofs.

## References

1. J. Cilleruelo, O. Serra and M. Wötzel, [Sidon set systems](https://doi.org/10.4171/RMI/1174), *Revista Matemática Iberoamericana* **36** (2020), 1527–1548, Theorem 1.3 and §6.1.
2. M. Wötzel, [The structure of Sidon set systems](https://journals.phil.muni.cz/eurocomb/article/view/35648), *EuroComb 2023*, extended abstract. [Preprint withdrawal](https://arxiv.org/abs/2211.14011), 2024.
