# Disproof of the Engbers–Erey conjecture on maximum average maximal-matching size in trees of fixed order and diameter

On 15 vertices at diameter 11, moving one leaf in the proposed extremal tree increases the mean size of a uniformly chosen maximal matching from $6$ to $259/43$. This refutes the upper bound itself in the odd-order, odd-diameter case of the conjecture of Engbers and Erey [1, 2].

## The two trees

A matching is maximal under inclusion if every edge meets a matching edge. Engbers and Erey asked which trees maximize the mean number of edges in such a matching at fixed order $n$ and diameter $d$. For $5\le d<n$, their conjecture as stated by Sui and Li [2, Conjecture 1.2] specifies a unique maximizer up to isomorphism in each of two parity cases. Start with the path $0,1,\ldots,d$.

- If $n+d$ is odd, attach $(n-d-1)/2$ additional two-edge arms at vertex 2.
- If $n,d$ are both odd, attach $(n-d-2)/2$ such arms at vertex 2 and a leaf at $d-2$.

Take the path $0,1,\ldots,11$, add the arm $2,12,13$, and join vertex 14 to $j$. Write $T_j$ for this tree. The proposed maximizer is $T_9$. We compare it with $T_3$.

Each tree contains the original path. Vertex 13 has the same distances as vertex 0 to vertices 2 through 11, and the new leaf at either location is at distance at most 10 from every other vertex. Thus both diameters are 11.

## Counting maximal matchings

Give a maximal matching of size $s$ weight $x^s$ and sum over matchings. The sum multiplies over components. The neighbor of a leaf must be matched, or their edge could be added. For each choice of its partner, delete the two endpoints and multiply the remaining sum by $x$. This works in both directions because every deleted edge meets the chosen edge.

For a path on $j$ vertices this gives $F_0=F_1=1$, $F_2=x$ and

$$
F_j=x(F_{j-2}+F_{j-3})\qquad(j\ge3).
$$

A center with two arms of length two and another path of length $j$ starting there has sum $B_j=x^2(F_{j+1}+2F_j)$. Either both short arms use their outer edges, leaving the center available, or one uses its inner edge and the other its outer edge.

In $T_3$, matching vertex 3 with vertex 2 leaves two disjoint edges, a path on eight vertices and an isolated vertex. Matching it with 4 or 14 instead leaves a component counted by $B_0=3x^2$ and a path on seven or eight vertices. Thus the sum is

$$
x^3(4F_8+3F_7)=3x^5+36x^6+4x^7.
$$

In $T_9$, the three partners $8,10,14$ give

$$
x(B_5 F_2+B_6 F_1+B_6 F_2)=7x^5+22x^6+7x^7.
$$

The mean is the derivative at one divided by the value at one. It is $259/43=6+1/43$ for $T_3$ and $216/36=6$ for $T_9$, proving the strict improvement.

Lean verifies the competing tree’s diameter and computes both rational averages independently by enumerating edge subsets. OpenAI Codex assisted with the example, recurrence and formalization.

## References

1. J. Engbers and A. Erey. [Extremal graphs for average sizes of maximal matchings](https://doi.org/10.1016/j.dam.2023.08.022). *Discrete Applied Mathematics* **341** (2023), 308–321.
2. L. Sui and Q. Li. [Extremal trees with fixed order and diameter for average size of maximal matchings](https://doi.org/10.1016/j.dam.2025.08.016). *Discrete Applied Mathematics* **377** (2025), 518–528, Conjecture 1.2.
