# Disproof of Bajnok’s Conjecture 9 on the minimum size of restricted double sumsets in cyclic groups

**Abstract.** In the cyclic group of order 444 we construct a set of size 19 with only 34 sums of two distinct elements. Bajnok's proposed minimum is 35. The construction puts a known seven-element example in a coset beside a full subgroup. The subgroup absorbs the mixed sums while the two omissions in the smaller example survive.

## The prediction

In $\mathbb Z/n\mathbb Z$ let $\rho(n,m)$ be the minimum of $|A+A|$ over sets of size $m$, and $\rho^\wedge(n,m)$ the corresponding minimum when the summands must differ. For $3\le m\le n$, Conjecture 9 of Bajnok predicts

$$
\rho^\wedge(n,m)=\min\bigl(\rho(n,m),2m-3\bigr)
$$

with $2m-4$ in place of $2m-3$ if both $n,m$ are even, or if $2m-2\mid n$ and $m$ is not of the form $2^k+1$ for $k\ge0$.

**Theorem.** We have $\rho^\wedge(444,19)\le34$ and $\rho(444,19)\ge35$. Since 19 is odd and $36\nmid444$, this contradicts the predicted minimum.

## A full coset and a partial coset

Let $H$ be the subgroup of multiples of 37 modulo 444. Take Bajnok's set $C_1$ modulo 12 and form

$$
C=\lbrace0,1,4,5,6,9,10\rbrace,\qquad A=H\cup(1+37C).
$$

These two parts have sizes 12 and 7. Distinct pairs of elements of $H$ give all of $H$, using $0+h$ for $h\ne0$ and $37+407$ for zero. Mixed pairs give $1+H$. Finally, the distinct pairs of elements of $C$ give precisely $1,2,3,4,5,6,7,9,10,11$ modulo 12. Their images in the last sum coset $2+H$ thus contribute ten points. The three cosets are disjoint, giving $12+12+10=34$ sums.

## The ordinary minimum cannot explain the example

Write the group as $\mathbb Z/12\mathbb Z\times\mathbb Z/37\mathbb Z$ by the Chinese remainder theorem. For an arbitrary 19-element set $B$, put $B_y=\lbrace z\in\mathbb Z/37\mathbb Z:(y,z)\in B\rbrace$ for $y\in\mathbb Z/12\mathbb Z$, let $S$ be the set of occupied indices and put $r=|S|$. Fix $x$ with $|B_x|=M$ maximal.

Cauchy–Davenport gives at least $M+|B_y|-1$ sums at index $x+y$ for every $y\in S$, since $2M-1\le37$. These indices are distinct. Each remaining index in $S+S$ supplies at least one more sum. Hence

$$
|B+B|\ge19+r(M-1)+|S+S|-r.
$$

As $|S+S|\ge r$, it suffices to treat $r(M-1)<16$. Together with $rM\ge19$ this forces $r\ge4$. For $4\le r\le12$, the bounds $\lceil19/r\rceil\le M\le1+\lfloor15/r\rfloor$ leave three possibilities.

* **$M=2$.** At least $19-r\ge7$ fibres have size two. Their indices form a set $T$ meeting $u-T$ for every $u$ modulo 12. Thus every sum fibre has at least three elements by Cauchy–Davenport, giving at least 36 sums.
* **$r=7$, $M=3$.** The same intersection argument gives $|S+S|=12$. The bound becomes $19+14+5=38$.
* **$r=5$, $M=4$.** If $|S+S|=5$, every $x+S$ with $x\in S$ equals $S+S$. But its elements sum to $5x+\sum_{y\in S}y$, which determines $x$ since 5 is a unit modulo 12. Thus $|S+S|\ge6$ and the bound is at least $19+15+1=35$.

This proves the ordinary lower bound and completes the disproof. The exact restricted minimum is left undetermined.

**Formal verification.** Lean takes both minima over actual subsets and verifies the construction, the ordinary lower bound and the failure of the formula. Discovered using GPT-6.2 Astra.

## References

1. B. Bajnok, [On the minimum size of restricted sumsets in cyclic groups](https://doi.org/10.1007/s10474-015-0546-1), *Acta Mathematica Hungarica* **148** (2016), 228–256, Conjecture 9 and [the construction on p. 4](https://arxiv.org/pdf/1305.2141#page=4).
2. B. Bajnok, [Open Problems About Sumsets in Finite Abelian Groups: Minimum Sizes and Critical Numbers](https://doi.org/10.1007/978-3-319-68032-3_2), *Combinatorial and Additive Number Theory II* (2017), 9–23, discussion after Conjecture 5.
3. B. Bajnok, [A Walk Through Some Newer Parts of Additive Combinatorics](https://doi.org/10.1007/978-3-031-62166-6_2), *Springer Proceedings in Mathematics & Statistics* **462** (2024), 17–33, Problem 9.
