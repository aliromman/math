# Proof of Chauve, Ponty and Wallner’s Conjecture 4.5 on extremal duplication–loss histories

Among rooted binary species trees with $k$ leaves, the caterpillar maximizes the number of ordered duplication–loss histories and the balanced tree minimizes it. Both characterizations hold for every terminal count $n\ge2$, strengthening the eventual comparison conjectured by Chauve, Ponty and Wallner [1]. For example, at $k=4,n=2$ the two counts are 39 and 34. The exponential growth factor in $n$ grows superlinearly with $k$ for caterpillars and asymptotically linearly for balanced trees.

## Histories and their generating functions

In the unranked model of [1], a lineage may duplicate into an ordered pair of histories on the same tree. Without a duplication it terminates at a leaf or splits at an internal vertex, continuing in both child trees or in just one if the other lineage is lost. Every continuing history has positive terminal count.

Write $h_T(n)$ for the number of histories with $n$ terminals and $H_T=\sum_{n\ge1}h_T(n)z^n$. At a leaf and at a fork with children $A,B$ the disjoint alternatives give

$$
H_\bullet=z+H_\bullet^2,\qquad
H_T=H_T^2+H_A+H_B+H_AH_B.
$$

In particular $h_T(1)=k$ for every shape. Put $P_T=1+H_T$ and $Q_T=P_T-H_T^2$. The input $Q_T$ is $1+z$ at a leaf and $P_AP_B$ at a fork.

## Comparing splits coefficient by coefficient

All inequalities of series in this section are coefficientwise. If two inputs give outputs $a,b$ in place of $H_T$, then

$$
b-a=\frac{Q_b-Q_a}{1-a-b}.
$$

In particular, increasing the input increases the output. If $Q_b=Q_a(1+D)$, then

$$
\frac{1+b}{1+a}-1=D\thinspace M(a,b),\qquad
M(a,b)=1+\frac{a+b+ab}{1-a^2-b-ab}.
$$

This follows by multiplying out. Geometric expansion shows that $M$ has nonnegative coefficients and increases in both arguments.

Consider either the balanced family, which divides leaf counts as evenly as possible at every fork, or the caterpillars, which split off one leaf each time. Subscripts now denote leaf counts in that family. Write $G_j=P_{j+1}/P_j-1$. We claim that the $G_j$ are nonnegative and nondecreasing, with strict increase in degree two.

First, $Q_2-Q_1=H_1+2H_1^2$ and

$$
G_1=\frac{Q_2-Q_1}{1-H_1^2-H_2-H_1H_2}\ge0.
$$

For $j\ge2$ the input gains $Q_{j+1}/Q_j-1$ are $G_{j-1}$ for caterpillars and $G_{\lfloor j/2\rfloor}$ for balanced trees. Indeed, the balanced products at sizes $2i,2i+1,2i+2$ are $P_i^2,P_iP_{i+1},P_{i+1}^2$. In either family

$$
G_j=G_{f(j)}M(H_j,H_{j+1})
$$

with the indicated nondecreasing index $f(j)<j$. This first proves positivity of the gains and monotonicity of the $H_j$. Since $M\ge1$ it gives $G_2\ge G_1$, and induction comparing successive products gives monotonicity of the gains. Each $G_j$ begins with $z$, while the multiplier begins with $1+(2j+1)z$. Hence the second coefficient increases strictly, first at $j=2$ and then at each step by the same recurrence.

For $2\le i\le j$, moving one leaf from the smaller child to the larger changes the input by

$$
P_{i-1}P_{j+1}-P_iP_j=P_{i-1}P_j(G_j-G_{i-1}).
$$

This is nonnegative and strict in degree two. Thus, within each family, balanced splitting minimizes the product and splitting off one leaf maximizes it. Induct on the tree, first replacing the children by their respective minimizers or maximizers, then optimizing the split. Any strict improvement in a child at degree two persists in the product. The factor $1/(1-a-b)$ propagates a strict improvement at degree two to every later coefficient. Equality at any $n\ge2$ therefore characterizes the indicated shape up to exchanges of children.

## Exponential growth

Chauve, Ponty and Wallner [1, Theorem 3.4] obtained an asymptotic formula for each fixed species tree. To compare growth across tree sizes we need only the exponential factor, which follows directly from the recurrence.

Root duplication gives $h_T(i+j)\ge h_T(i)h_T(j)$ for $i,j\ge1$. Every fixed tree has an exponential upper bound. Recursively solve $H=H^2+Q-1$ by the branch $(1-\sqrt{1-4(Q-1)})/2$, analytic near zero since $Q(0)=1$. Fekete’s lemma applied to the logarithms gives

$$
E(T)=\lim_{n\to\infty}h_T(n)^{1/n}=\sup_{n\ge1}h_T(n)^{1/n}\ge k.
$$

For caterpillars the second coefficient increases by at least $k^2$ on passing from $k-1$ leaves to $k$. Thus $4h_T(2)\ge k^3$ and $E(T)\ge k^{3/2}/2$.

For a balanced tree let $U=16kz+U^2$ with zero constant term and put $w(s)=(s+s^2)/16$. A subtree with $sk$ leaves satisfies $H\le w(s)U$. At a leaf this follows by comparison in the quadratic recurrence since $16kw(1/k)\ge1$ and $w\le1$. At a split into fractions $x,y$ of the original $k$ leaves, $x\le2y$, $y\le2x$ and

$$
w(x+y)^2+w(x)w(y)\le\frac{(x+y)^2+xy}{64}
\le\frac{xy}{8}=w(x+y)-w(x)-w(y).
$$

The middle inequality follows from $(2x-y)(2y-x)\ge0$. Since $U^2\le U$, substitution into the recurrence gives the bound by induction on the coefficients. The Catalan coefficients of $U$ give $E(T)\le64k$.

## One limiting slope

Replace each leaf of a tree of growth $r$ by the same tree $B$ of $m$ leaves. This substitutes $Q_B-1$ for $z$ in the outer series. Indeed, the leaf equation then becomes $H=Q_B-1+H^2$, whose unique solution with zero constant term is $H_B$. Every fork above it still obeys the same recurrence.

The series $Q_B-1$ has linear term $mz$ and exponentially bounded coefficients, so for some $C_B\ge0$,

$$
mz\le Q_B-1\le\frac{mz}{1-C_B z}.
$$

The lower substitution gives growth at least $mr$. The outer series is bounded coefficientwise by $1/(1-rz)$, so the upper substitution gives growth at most $mr+C_B$.

Write $b_k$ for balanced growth. Grafting a balanced tree of $m$ leaves beneath a complete tree of $2^h$ leaves gives a balanced tree. Taking $m=2$ shows that $b_{2^h}/2^h$ increases to some $c\in[1,64]$. For every fixed $m$ the two grafting bounds now give $b_{m2^h}/(m2^h)\to c$.

Finally $b_k$ is nondecreasing by the coefficient comparison. Fix $M\ge1$ and choose $h$ so $M2^h\le k<2M2^h$. Bracket $k$ by $m2^h,(m+1)2^h$ with $M\le m<2M$. Only finitely many such $m$ occur, and the ratio of the endpoints is at most $1+1/M$. Taking $k\to\infty$ and then $M\to\infty$ gives $b_k/k\to c$.

Lean counts the alternatives as finite disjoint unions and proves the extremal characterizations, the root limits and both growth assertions. Discovered using GPT-6.2 Astra.

## Reference

1. C. Chauve, Y. Ponty and M. Wallner. [Counting and sampling gene family evolutionary histories in the duplication-loss and duplication-loss-transfer models](https://doi.org/10.1007/s00285-019-01465-x). *Journal of Mathematical Biology* **80** (2020), 1353–1388, §4.2, Conjecture 4.5.
