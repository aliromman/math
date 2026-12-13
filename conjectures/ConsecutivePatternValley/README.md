# Disproof of Bevan and Threlfall’s Conjecture 22 on unimodality of consecutive pattern counts

**Abstract.** Among permutations of seven letters with exactly eight inversions, the mean number of consecutive copies of $51234$ is smaller than at both seven and nine inversions. A calculation with inversion enumerators gives this local minimum without listing permutations.

## A valley at eight inversions

Bevan and Threlfall's Conjecture 22 concerns a fixed permutation $\pi$ of length $k\ge1$ and $n\ge k+2$. In the uniform distribution on permutations of $n$ letters with exactly $m$ inversions, let $E_m$ be the expected number of windows of length $k$ with relative order $\pi$. Each starting position counts separately. The conjecture says that $E_m$ is weakly increasing up to some peak and weakly decreasing thereafter, for $0\le m\le\binom n2$.

**Counterexample.** Take $k=5$, $n=7$ and $\pi=51234$. The largest entry of a matching window must come first, followed by four increasing entries.

| Inversions | Permutations | Total copies | Mean |
| ---: | ---: | ---: | ---: |
| 7 | 359 | 12 | $12/359$ |
| 8 | 455 | 15 | $3/91$ |
| 9 | 531 | 18 | $2/59$ |

Both neighboring means exceed $3/91$. A peak at or before eight would forbid the rise to nine, while any later peak would forbid the fall from seven to eight.

## Counting marked windows

Write $[j]_q=1+q+\cdots+q^{j-1}$ and define the factorial $[j]_q!$ as the product of these polynomials for indices 1 through $j$. Inserting the largest letter into a permutation of length $j-1$ adds each number of inversions from zero to $j-1$ once. Thus the layer sizes are the coefficients of $[7]_q!$. Successive multiplication gives $359,455,531$ in degrees $7,8,9$.

Fix one of the three five-entry windows and sort its entries. Every outside position lies entirely before or after the window, so the **number** of inversions involving outside positions is preserved. All $5!$ reorderings of a sorted window therefore supply a factor $[5]_q!$ to the inversion enumerator. Keeping just the order $51234$ replaces that factor by $q^4$. Summing over the three possible marked windows gives

$$
3q^4\frac{[7]_q!}{[5]_q!}=3q^4[6]_q[7]_q.
$$

The coefficients in degrees $7,8,9$ are respectively $3\cdot4$, $3\cdot5$, $3\cdot6$. Dividing by the layer sizes yields the stated means. The total copy count rises throughout these three layers, but the denominators grow at different rates.

**Formal verification.** Lean counts the three layers and all matching windows directly, with the pattern written in zero-based ranks as $(4,0,1,2,3)$. It checks the rational comparisons and excludes every peak. OpenAI Codex assisted with the example and proof.

## Reference

D. Bevan and D. Threlfall, [Thresholds for Patterns in Random Permutations with a Given Number of Inversions](https://doi.org/10.37236/12601), *Electronic Journal of Combinatorics* **31** (2024), P4.6, Conjecture 22, p. 20.
