# Disproof of Hwang’s conjecture on adding cells to a triangular permutation board

**Abstract.** Adding four cells to the lower triangular board of order eight can allow 589 permutations, compared with 584 for Hwang's antidiagonal choice. The improvement persists at every even order $n=2d\ge8$ with $d$ added cells. The proof tracks the permanent after adding the same indeterminate to each matrix entry.

## The proposed extremum

Start with the cells $(i,j)$ satisfying $1\le j\le i\le n$. A permutation is allowed when every $(i,\sigma(i))$ is allowed. The number of such permutations is the permanent of the board's zero-one matrix. For $n\ge1$ and $2d\le n$, Hwang conjectured that among all additions of $d$ cells strictly above the diagonal the choice

$$
(i,n+1-i),\qquad 1\le i\le d,
$$

maximizes the permanent. Hwang proved optimality for fixed $d$ and sufficiently large $n$. The counterexamples below lie on the boundary $n=2d$.

**Theorem.** For $n=8$, replace Hwang's four cells by

$$
(1,8),\quad(2,6),\quad(2,7),\quad(3,7).
$$

For $n=2d\ge8$ make the same replacement within the central eight rows and columns, leaving the $d-4$ outer antidiagonal additions in place. In every case the permanent strictly increases.

## The eight-row calculation

Call the old and new boards $A$ and $B$. For a board $M$ of order $n$ put $P_M(x)=\operatorname{per}(M+xJ)$, where $J$ is all ones. The coefficient of $x^{n-k}$ counts placements of $k$ nonattacking rooks on allowed cells times $(n-k)!$, since every placement extends to that many unrestricted permutations.

At order eight the constants are $P_A(0)=584$, $P_B(0)=589$. The full difference is

$$
P_B-P_A=5+269x+1818x^2+5250x^3+7536x^4+5280x^5+1440x^6.
$$

For a direct way to reproduce the calculation, start with weight 1 on the empty column set. In each row, send the weight of every set $S$ to $S$ itself and to each $S\cup\lbrace j\rbrace$ with $j$ allowed and unused, summing incoming weights. These are precisely the choices of leaving the row empty or placing a rook. Grouping final weights by set size gives the differences for $k=0,\ldots,8$,

$$
0,\ 0,\ 2,\ 44,\ 314,\ 875,\ 909,\ 269,\ 5.
$$

## Extending the board

Adjoin one outer index at the beginning or end, preserving the triangular rule and adding no new cells above the diagonal. On polynomials this applies the operator

$$
T(P)=(1+x)P+x(1+x)P'.
$$

Indeed, using the new diagonal entry contributes $(1+x)P$. Otherwise the new row and column replace one old matched pair by two entries of weights $x$ and $1+x$. Summing over the omitted entry gives $P'$ by the product rule.

Adjoin one index at each end. This gives $T(T(P))$. Allowing the new upper-right corner adds exactly the minor obtained by deleting the first row and last column, since that entry increases by one. In this minor the remaining new row and column both have weight $1+x$ everywhere. The same argument now gives the full transformation

$$
P\longmapsto T(T(P))+(1+x)P+(1+x)^2P'.
$$

It is linear and preserves coefficientwise nonnegativity and strict positivity of the constant term. Apply it $d-4$ times to the initial difference and evaluate at zero. This proves the theorem.

**Formal verification.** Lean verifies the initial polynomial by inclusion–exclusion at nine points and a degree bound. It proves the border transformation and the strict comparison for all indicated orders. OpenAI Codex assisted with the counterexample and proof.

## Reference

S.-G. Hwang, [Permutations with partially forbidden positions](https://mathnet.or.kr/mathnet/kms_tex/977985.pdf#page=11), *Journal of the Korean Mathematical Society* **38** (2001), 793–808, §3, p. 803.
