# Solution to Faustini and Vargas’s Problem 6.7 on flag vectors of connected split matroids

**Abstract.** Two rank-three connected split matroids on eleven elements have the same number of faces in every dimension. Yet their base polytopes have 75,887 and 75,888 incidences of a vertex with a four-face. The difference comes from a single change in the distribution of four-face sizes. This answers Faustini and Vargas [1, Problem 6.7] in the negative.

## Two arrangements of six lines

A base polytope is the convex hull of the indicator vectors of the bases. Its face vector counts faces by dimension. The flag vector counts chains of faces with specified dimensions. Faustini and Vargas proved that for connected sparse paving matroids the former determines the latter. They asked whether this extends to connected split matroids.

On $\lbrace0,\ldots,10\rbrace$ take as bases all triples contained in none of the lines in the corresponding row. We write a line as a string of its points, with $a$ standing for 10.

| Matroid | Three points | Four points | Five points |
|---|---|---|---|
| A | 015, 026, 034 | 1378, 2479 | 5689a |
| B | 012, 345, 678 | 0369, 147a | 2589a |

Distinct lines meet in at most one point. With rank three and line capacities two, the split presentation conditions are $3\le11-|L|+2$ and $|L\cap M|+3\le4$ for distinct lines. Both hold. To see basis exchange directly, remove a point of one basis absent from a second basis. The remaining pair lies on at most one listed line. If there is such a line, choose a point of the second basis outside it. Otherwise any point of the second basis outside the pair works. The lines exclude disjoint sets of triples, leaving $\binom{11}3-3-8-10=144$ bases each.

To exchange two prescribed points, fix a third point and choose a fourth outside the lines through it and either prescribed point. Each pair lies on at most one listed line, excluding at most three further points. Among the eight candidates at least two remain. Thus either prescribed point completes the same pair to a basis, giving connectedness.

## A face count by intersections

Here is a finite enumeration directly from the two rows. Represent a face by its set of bases. Start with the whole set and process the following 28 conditions, one at a time. For each condition keep every set already found and add its nonempty intersection with the set satisfying that condition. Discard duplicates.

* For each point $i$, use both $i\in B$ and $i\notin B$.
* For each listed line $L$, use $|B\cap L|=2$.

These are tight valid inequalities, so each nonempty intersection is a face. For completeness, sort any exposing weights in decreasing order. The weight of a basis is a constant plus a nonnegative linear combination of its intersection sizes with successive prefixes. Scanning the points in this order, keep each point that preserves independence. After every prefix the points kept form a maximal independent subset there and thus attain its rank. Thus a face is determined by requiring full rank on the prefixes where the weight drops.

A prefix of rank one is a singleton. Rank three requires the basis to avoid the complement. A prefix of rank two with two points requires both. A larger rank-two prefix lies on a listed line, since any two of its points determine the unique line containing each triple through them. Tightness requires two points on that line and avoidance of its points outside the prefix. This proves completeness.

For each retained set choose a basis $B$ in it. On the eleven points join $i\in B$ to $j\notin B$ whenever replacing $i$ by $j$ gives another retained basis of this face. Its dimension is eleven minus the number of components, including isolated points. Indeed the corresponding coordinate differences span the face directions. To see this, match $B\setminus B'$ to $B'\setminus B$ by feasible exchanges for any other maximizing basis $B'$. For each incoming $j\in B'\setminus B$, the unique circuit of $B\cup\lbrace j\rbrace$ consists of $j$ and precisely the elements of $B$ it can replace. For a set $J$ of incoming elements, let $H$ consist of the elements of $B\setminus B'$ that some $j\in J$ can replace before we impose tightness. Then $H\cup(B\cap B')$ spans $J$. Since $J\cup(B\cap B')$ is independent, comparison of ranks gives $|H|\ge|J|$. Hall's theorem supplies the matching. Each exchange has nonpositive weight gain, and the gains sum to zero, so each is tight. The differences on a spanning tree of each component are independent and span all differences there.

## The single discrepancy

Each enumeration gives 39,793 nonempty faces. The counts from dimension zero through ten are

$$
(144,1518,5146,9224,10368,7802,3970,1324,268,28,1).
$$

For the four-faces, group the retained sets by cardinality.

| Vertices | 5 | 7 | 8 | 9 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| A | 3840 | 414 | 2329 | 2927 | 741 | 117 |
| B | 3840 | 414 | 2328 | 2928 | 741 | 117 |

The second distribution has one fewer eight-vertex face and one more nine-vertex face. Weighting the columns by their sizes gives the two different flag entries claimed above. These eleven-element examples also contradict the affirmative computational check through twelve elements reported immediately after Problem 6.7 in version 2 of [1].

**Formal verification.** Lean verifies the connected split presentations and counts faces using tight exchanges at each basis. Counting at the least basis gives ordinary face counts. Counting at every incident basis gives the vertex–four-face flags. Discovered using GPT-6.2 Astra.

## Reference

1. T. Faustini and A. Vargas. [Almost-valuative invariants of connected split matroids: The cd-index](https://arxiv.org/abs/2512.05250v2). arXiv:2512.05250v2 (2026), Problem 6.7 in the revised version and Problem 6.5 in the first version.
