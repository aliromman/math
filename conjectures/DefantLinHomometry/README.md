# Disproof of Defant and Lin’s Conjecture 10.2 on down-degree homometry in ν-Tamari lattices

**Abstract.** For $\nu=EENENENNEEEEEN$, two rowmotion orbits have length six but total down-degrees 18 and 17. This disproves Defant and Lin’s Conjecture 10.2 [1]. We give both cycles and a direct check using only the order on bracket vectors.

## Computing rowmotion from the order

The down-degree of a lattice element is its number of lower covers. The conjecture says that in a fixed $\nu$-Tamari lattice the length of a rowmotion orbit determines the sum of its down-degrees.

Let $h_i$ be the height after $i$ steps of the path, starting at $h_0=0$. Write $f_k$ for the last index at height $k$. In the bracket model [1, Definition 3.2], a vector $b$ satisfies

$$
h_i\le b_i\le5,\qquad b_{f_k}=k,\qquad b_j\le b_i\quad(i<j\le f_{b_i}).
$$

The order is componentwise and the meet is componentwise minimum. For a vector $x$, let $C(x)$ be the maximal vectors strictly below $x$. Put $p(x)$ equal to the meet of $x$ and all members of $C(x)$. By [1, Proposition 2.2], rowmotion sends $x$ to the greatest $y$ with $x\wedge y=p(x)$.

## Two orbits

Here $(f_0,\ldots,f_5)=(2,4,6,7,13,14)$. Omit these fixed positions and write the remaining nine entries in order. Each half of the table gives the vector, its meet with its lower covers and its down-degree. Read downward and wrap the last row back to the first.

| First orbit | Meet | Degree | Second orbit | Meet | Degree |
|---|---|---:|---|---|---:|
| 005355554 | 003255544 | 3 | 333344444 | 301244444 | 3 |
| 553255544 | 532255444 | 3 | 501255555 | 301255554 | 2 |
| 532255444 | 321254444 | 4 | 333355554 | 301255544 | 4 |
| 321254444 | 211244444 | 3 | 501255544 | 301255444 | 2 |
| 211244444 | 101244444 | 2 | 333355444 | 301254444 | 4 |
| 101555555 | 001355554 | 3 | 501254444 | 301244444 | 2 |

The following finite calculation verifies the table. Start with the empty suffix and insert entries from right to left. At a free position try each integer $k$ from $h_i$ to 5. Keep it exactly when all entries already placed through position $f_k$ are at most $k$. At a fixed position insert only its prescribed height. This gives 427 vectors, since each bracket condition is tested as soon as its left endpoint is inserted.

For each row vector $x$, list its strict predecessors and discard any lying below another strict predecessor. Counting and taking minima gives the degree and meet shown. Finally retain all vectors $z$ with $\min(x,z)=p(x)$ coordinatewise. Their componentwise maximum is the next listed vector, itself in the retained set. This checks the greatest-element condition even at the wraparound.

The six entries in each orbit are distinct. Their degree sums are $3+3+4+3+2+3=18$ and $3+2+4+2+4+2=17$, as required.

**Formal verification.** Lean generates the bracket lattice, checks the lower covers and greatest-element tests, and proves the two cycles have equal lengths and unequal sums. Discovered using GPT-6.2 Astra.

## Reference

1. C. Defant and J. Lin. [Rowmotion on m-Tamari and biCambrian lattices](https://doi.org/10.5070/C64163852). *Combinatorial Theory* **4** (2024), no. 1, §§2.3 and 3.2, Conjecture 10.2.
