# Proof of the sharp lattice-square ratio in Bárány and Füredi’s covering-radius conjecture

**Abstract.** For lattice squares the sharp upper bound on area times covering radius divided by lattice diameter is $3/2$. We compute all three quantities from one side vector. Solutions to the negative Pell equation then give counterexamples to Bárány and Füredi's proposed factor $(1+\sqrt2)/2$ at arbitrarily large diameters.

## The comparison

The lattice diameter $\ell(P)$ is one less than the largest number of lattice points on a line in $P$. The covering radius $\mu(P)$ is the infimum of positive $r$ for which $\mathbb Z^2+rP$ covers the plane. Bárány and Füredi [1, §3, after (6)] proposed comparing $|P|\mu(P)$ with $(1+\sqrt2)\ell(P)/2$. Their own example $Q^6(t)$ gives ratio $16/13$ at $t=1$, already exceeding this factor. We determine the optimum within the class of squares with lattice vertices.

**Theorem.** Every nondegenerate lattice square satisfies $|P|\mu(P)\le3\ell(P)/2$. Equality holds for the square with vertices $(0,0),(2,1),(1,3),(-1,2)$.

## Three exact formulas

By a lattice translation and grid symmetries take adjacent side vectors $(a,b)$ and $(-b,a)$ at the origin with integers $a\ge b\ge0$, $a>0$. Put $D=a^2+b^2$. We claim

$$
|P|=D,\qquad \mu(P)=\frac{a+b}{D},\qquad
\ell(P)=\left\lfloor\frac Da\right\rfloor.
$$

The determinant gives the area. Centering the square at the origin translates every covering by the same vector at fixed scale, so it does not affect the radius. The centered square has defining inequalities $|ax+by|\le D/2$ and $|ay-bx|\le D/2$. Rounding each coordinate to the nearest integer leaves both forms bounded in absolute value by $(a+b)/2$. At $(1/2,1/2)$ the coordinate errors from every lattice point have magnitudes at least $1/2$. According to their relative signs, one of the two forms adds the magnitudes with coefficients $a,b$. This proves equality.

On a line with at least two lattice points, all lattice points occur at integer steps of a primitive direction $(i,j)$. Convexity fills the string between the first and last. For any nonzero integer direction, at least one of $|ai+bj|,|aj-bi|$ is at least $a$. For an axial direction this is immediate, and otherwise one form adds the magnitudes. Each form has range of length $D$ on $P$, so a string of $k$ steps has $ka\le D$. Conversely, on $y=b$ the uncentered square contains every point with $-b^2/a\le x\le a$, by substitution in $0\le ax+by,ay-bx\le D$. This gives the required string.

## Sharpness and large diameters

Write $m=\lfloor b^2/a\rfloor$. We need $2(a+b)\le3(a+m)$. A violation would give $2b-a\ge3m+1$, hence

$$
a(2b-a)\ge3am+a>3b^2-2a.
$$

For $a\ge4$ this contradicts $a^2-2ab+3b^2=3(b-a/3)^2+2a^2/3>2a$. For $a=1,2,3$ the respective maxima of $(a+b)/(a+m)$ over $0\le b\le a$ are $1,3/2,4/3$. At $(2,1)$ the area, radius and diameter are $5,3/5,2$.

For the unbounded family start at $(p,q)=(7,5)$ and iterate $(p,q)\mapsto(3p+4q,2p+3q)$. This preserves $p^2-2q^2=-1$ and increases $q$ without bound. Take $(a,b)=(q,p-q)$, admissible since $q\le p<2q$. Then $D/q=4q-2p-1/q$, so

$$
\frac{|P|\mu(P)}{\ell(P)}=\frac p{4q-2p-1}>\frac{1+\sqrt2}{2}.
$$

Indeed the inequality reduces to $2\sqrt2\thinspace p>4q-1$. Squaring gives $8q>9$ by the Pell equation. Since $\ell(P)\ge q$, the excess persists at arbitrarily large lattice diameter.

Lean verifies the line and string definitions, the formulas for the normalized squares, the sharp bound and the unbounded family. The area-five example refutes both the lattice-polygon and general convex-body comparisons. Discovered using GPT-6.2 Astra.

## Reference

1. I. Bárány and Z. Füredi. [On the lattice diameter of a convex polygon](https://www.renyi.hu/~barany/cikkek/84.pdf). *Discrete Mathematics* **241** (2001), 41–50, §3.
