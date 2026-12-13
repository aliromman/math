# Obstructions to 33-point extensions of specified order types in Erdős Problem 107

**Abstract.** We study the heptagon case of the Erdős–Szekeres conjecture by prescribing part of a 33-point order type. A finite satisfiability calculation excludes every heptagon-free extension to 33 points of the 30-point order types obtained by deleting any two labels from a classical 32-point example. One specified 27-point order type also suffices. The unrestricted 33-point assertion remains open.

## The extension problem

Erdős and Szekeres [1, 2] asked for the least size of a planar point set in general position that forces $k$ points in convex position. Here general position excludes three collinear points, and the convex polygon may contain other points. Their proposed threshold $2^{k-2}+1$ is [Erdős Problem 107](https://www.erdosproblems.com/107). The first unsettled case is $k=7$, with proposed threshold 33. Baek and Balko [4] proved the conjecture for decomposable sets.

One-point saturation of the classical construction is known [3]. We allow several points to change and keep only the signs of the oriented areas of triples of the retained points. These signs form the *order type*. The coordinates of all retained points are free to move subject to those signs.

Use $p_i=(i,y_i)$ for $0\le i<32$, with heights from [5, §2.4] in the following order.

~~~text
    0     5     9    12    14    15   193    196
  198   199   221   223   224   229   230    232
 3537  3539  3540  3545  3546  3548  3570   3571
 3573  3576 49798 49799 49801 49804 49808 280909
~~~

**Computational result.** Every general-position set of 33 points containing one of the following order types has seven points in convex position.

* Retain any 30 of the 32 labels.
* Retain the 27 labels left after deleting $0,2,12,17,28$.

For comparison, adding $(-1,-6)$ to the full example produces exactly one convex heptagon. Its vertices are $(x,(11x-x^2)/2)$ for $x=-1,0,\ldots,5$. This can be checked by the four-point test below. Other 33-point examples with a single heptagon appear in [6, §38].

## Necessary conditions on signs

Write $[a,b,c]$ for the sign of $\det(b-a,c-a)$. Assign one Boolean variable to each increasing triple with at least one new point. Fix all other increasing triples by the coordinates and extend by alternation. We derive constraints that every heptagon-free realization would satisfy. Sufficiency for realizability is unnecessary.

**Orders at a pivot.** At each pivot $p$ choose another point $e$ and set $E=e-p$. For $A=a-p$ with $a\ne p,e$ the number

$$
h(A)=\frac{E\cdot A}{\det(E,A)}
$$

is defined. For two such vectors the numerator of $h(A)-h(B)$ over the common denominator $\det(E,A)\det(E,B)$ is $\lVert E\rVert^2\det(A,B)$. Its sign after division is therefore $[p,e,a][p,e,b][p,a,b]$. These products specify a strict order. For each triple of comparisons forbid both directed three-cycles. Number the retained labels first, starting at zero. Use reference label zero except at pivot zero, where the reference is one. At that pivot label the new points in decreasing order of $h$, which loses no realizations.

**Four-point test.** For a quadruple $a,b,c,d$, the coefficients of its affine dependence have signs, up to a common reversal,

$$
([b,c,d],-[a,c,d],[a,b,d],-[a,b,c]).
$$

They cannot all agree, since the coefficients sum to zero. In a one-against-three split, the lone point is inside the triangle of the others. A two-against-two split gives intersecting diagonals and hence a convex quadrilateral. Seven points are in convex position exactly when every quadruple is convex. Indeed a nonextreme point lies in a triangle of the others by planar Carathéodory and general position.

For retained quadruples fix a convexity flag by this test. For each remaining quadruple exclude equal signs and require every two-against-two split to imply its flag. In each seven-set require at least one false flag. The one-way implication suffices because it forces all 35 flags of a convex heptagon.

**Hexagon test.** For every convex hexagon of retained points, take four cyclically consecutive vertices $a,b,c,d$ counterclockwise. For each new point $q$ forbid

$$
[a,b,q]=+1,\qquad [b,c,q]=-1,\qquad [c,d,q]=+1
$$

simultaneously. A point outside a convex polygon sees a consecutive chain of edges, those whose supporting lines have the point on the exterior side. Here the chain consists of $bc$ alone. Replacing that edge by $bq,qc$ would give a convex heptagon.

## Finite calculation and scope

For each of the $\binom{32}{2}=496$ deletion pairs, list the increasing-triple signs of its 30 remaining labels. Do this in both forward and reverse label order, encoding negative signs by zero and positive signs by one. Complement the bits if the first bit is one. Keeping the lexicographically smaller string gives 44 distinct tables. Relabeling and reflection preserve the existence of an extension.

CaDiCaL reports unsatisfiability for all 44 tables and for the 27-label test with six new labels. In the latter test the encoding has 33,147 variables and 943,668 clauses. The corresponding 32-point control is satisfiable. Every geometric counterexample with the specified signs would supply a satisfying assignment, which proves the stated exclusions subject to the finite calculation.

Lean records the full threshold conjecture and the 33-point upper-bound statement. The finite exclusions use a separate Boolean computation. Neither the geometric reduction nor a solution of Problem 107 is proved in Lean here. The extension tests were developed using GPT-6.2 Astra.

## References

1. P. Erdős and G. Szekeres. [A combinatorial problem in geometry](https://www.numdam.org/item/CM_1935__2__463_0.pdf). *Compositio Mathematica* **2** (1935), 463–470.
2. P. Erdős and G. Szekeres. [On some extremum problems in elementary geometry](https://www.renyi.hu/~p_erdos/1960-09.pdf). *Annales Universitatis Scientiarum Budapestinensis de Rolando Eötvös Nominatae, Sectio Mathematica* **3–4** (1961), 53–62.
3. G. Damásdi, Z. Dong, M. Scheucher and J. Zeng. [Saturation results around the Erdős–Szekeres problem](https://doi.org/10.4230/LIPIcs.SoCG.2024.46). *SoCG 2024*, LIPIcs **293**, article 46.
4. J. Baek and M. Balko. [The Erdős–Szekeres conjecture revisited](https://doi.org/10.4230/LIPIcs.SoCG.2025.13). *SoCG 2025*, LIPIcs **332**, article 13.
5. Erdős Problem a Day. [Erdős Problem 107, working report](https://erdosproblemaday.com/report/107). 28 July 2026, §2.4.
6. B. Georgiev, J. Gómez-Serrano, T. Tao and A. Z. Wagner. [Mathematical exploration and discovery at scale](https://arxiv.org/html/2511.02864v3#S38). arXiv:2511.02864v3, §38.
