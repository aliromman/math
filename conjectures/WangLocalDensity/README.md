# Proof of the leaf-extension theorem for Wang’s local-density maximizers

Every proper nonempty subtree of a finite tree is contained in a proper subtree of at least the same local density that contains a leaf of the original tree. In particular, every maximizer extends to a leaf-containing maximizer. A maximizer need not itself contain a leaf. Wang’s Example 18 [1] already shows this on a path. We give a nonpath example and determine all its maximizers.

## Extension by averaging

For a finite connected simple graph $G$, let $S$ be a proper nonempty connected vertex set. Throughout, connectivity refers to the induced subgraph. Choose $U$ uniformly among all connected vertex sets containing $S$. Wang’s local density on trees extends to this setting by

$$
D_G(S)=\frac{\mathbb E[|U|-|S|]}{|V(G)|-|S|}.
$$

Suppose the complement of $S$ splits into nonempty parts $A,B$ with no edges between them. The choices $U\cap A$ and $U\cap B$ are independent. Indeed, $U$ is connected precisely when both $S\cup(U\cap A)$ and $S\cup(U\cap B)$ are connected, since paths from either part must meet $S$ before reaching the other. Thus the choices form a Cartesian product with the uniform distribution. Filling in all of $B$ preserves the distribution of the choice in $A$, and conversely. Hence

$$
D_G(S)=\frac{|A|D_G(S\cup B)+|B|D_G(S\cup A)}{|A|+|B|}.
$$

At least one larger proper set has density at least $D_G(S)$. Repeat until the complement is connected. In a tree exactly one edge joins the two connected sides. If the enlarged set is a singleton, it is a leaf. Otherwise its induced tree has at least two leaves, at most one of which meets the joining edge. This proves the extension theorem.

## Three maximizers on a double broom

Take the path $0,1,\ldots,10$ and attach three new leaves to each endpoint. The resulting tree has 17 vertices. Its maximum local density is $31/52$, attained exactly at $\lbrace5\rbrace$ and the two subtrees consisting of one end star and the full path from its center to vertex 5. Thus the universal reading of Wang’s Conjecture 20, that every maximizer contains a leaf, fails even on a tree with six leaves.

To verify this, orient an edge toward one of the two components $C$ obtained by deleting it. Root $C$ at that end of the edge. Choose uniformly between the empty set and all connected subsets containing the root, giving equal probability to each individual choice. Let $d(C)$ be the expected size divided by $|C|$. The averaging argument expresses $D_T(S)$ as the size-weighted average of these scores over the components outside $S$. Every score occurs by taking the opposite side of an edge for $S$. Consequently $S$ maximizes density precisely when every outside component has maximum score.

For a path edge the branch has a stem of $h$ vertices before a star center, with $0\le h\le9$. Choices stopping short of the center have sizes $0,\ldots,h$. Reaching the center gives $h+1$ vertices and an arbitrary subset of the three leaves. The eight subsets contribute twelve leaf occurrences. Thus

$$
d_h=\frac{h(h+1)/2+8(h+1)+12}{(h+4)(h+9)},\qquad
\frac{31}{52}-d_h=\frac{(h-4)(5h-19)}{52(h+4)(h+9)}.
$$

For integral $h$ the difference is nonnegative, with equality only at four.

An edge to a leaf gives score $1/2$ toward the leaf. In the other direction the 16-vertex branch permits the empty choice or the adjacent center with any subset of its two remaining leaves and a choice on the opposite stem with $h=9$. There are $1+4\cdot18=73$ choices. The nonempty choices contribute $72\cdot2+4(45+80+12)=692$ vertices in total. The score is $692/(73\cdot16)=173/292<31/52$. Only the two branches extending outward from vertex 5 have maximum score. Omitting either or both gives the three claimed maximizers.

Lean checks the general averaging and extension theorems and independently classifies the maximizers by enumerating connected sets. Discovered using GPT-6.2 Astra.

## Reference

1. R. Wang. [Extrema of local mean and local density in a tree](https://doi.org/10.37236/13813). *Electronic Journal of Combinatorics* **33** (1) (2026), P1.60, Example 18 and Conjecture 20, p. 19.
