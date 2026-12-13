# Permutation peak polynomials

**Abstract.** Peak polynomials describe the number of permutations with a prescribed set of local maxima. We derive the last-peak recurrence and explain Alex Chengyu Li's coefficient theorem. In the rising binomial basis, the coefficients form a symmetric concave sequence after adjoining zero at each end.

## Counting by the last peak

An interior position $i$ of a permutation of $[n]$ is a peak if $\pi_{i-1}<\pi_i>\pi_{i+1}$. A finite set $S$ is admissible if every element is at least two and no two are consecutive. Write $m=\max S$, with $m=0$ for the empty set. The normalization of Billey, Burdzy and Sagan is

$$
\lvert\lbrace\pi\in S_n:\operatorname{Peak}(\pi)=S\rbrace\rvert
=2^{n-|S|-1}p_S(n)\qquad(n>m).
$$

A permutation with no peaks decreases to 1 and then increases. Choosing the entries left of 1 determines it, so $p_\varnothing=1$. Inadmissible sets have polynomial zero.

For nonempty admissible $S$, remove $m$ to obtain $A$. Choose the first $m-1$ entries and give them peak set $A$ in relative order. Require no peaks internal to the remaining $n-m+1$ entries. The only possible additional peaks are $m-1$ and $m$, and they cannot occur together. Partitioning the count according to these alternatives, including the possibility of neither, and dividing by the scaling factor gives

$$
p_S(x)=p_A(m-1)\binom{x}{m-1}-2p_A(x)-p_{A\cup\lbrace m-1\rbrace}(x). \tag{1}
$$

This constructs the polynomials by induction, of degree at most $m-1$. The count also works at $n=m$ with a one-entry final block, forcing $p_S(m)=0$.

## Li's reflected coefficients

Write $\nabla f(x)=f(x)-f(x-1)$ and $h_j=\nabla^j p_S(m)$. The backward Newton formula reads

$$
p_S(m+s)=\sum_{j=1}^{m-1}h_j\binom{s+j-1}{j}.
$$

**Coefficient theorem (Li).** With $h_0=h_m=0$, we have $h_j=h_{m-j}$ and $2h_j\ge h_{j-1}+h_{j+1}$ for $1\le j<m$. Moreover $h_1=h_{m-1}=p_A(m-1)>0$.

To see where the symmetry enters, put $f=p_A$ and $G_m=p_{A\cup\lbrace m\rbrace}$. The reflected expression for the coefficients is

$$
h_j=f(m)-\nabla^j f(m)-\nabla^{m-j}f(m),\qquad 0\le j\le m. \tag{2}
$$

Here is a verification by induction on the last position. First suppose $A$ has maximum $a$. At the forbidden position $m=a+1$ the expression in (2) vanishes. Indeed, $\nabla^j f(a+1)=\sum_{i\ge j}\nabla^i f(a)$ by telescoping, and the two tails in (2) are complementary by the symmetry already proved for $A$. For empty $A$ the initial forbidden position is 1 and the same assertion follows from $f=1$.

At an allowed position let $c_j$ be the right side of (2). For $0\le j<m$,

$$
c_j-c_{j+1}=-\nabla^j f(m-1)+\nabla^{m-1-j}f(m-1).
$$

These are exactly the differences of orders $j$ at $m-1$ of the right side of (1), by the preceding step and $\nabla^j\binom{x}{m-1}|_{x=m-1}=1$. Since differences at $m-1$ equal consecutive differences of coefficients at $m$, and $c_m=0$, this proves (2).

## The folded minimum

Put $b_i=\nabla^i f(m-2)$. Expanding twice by the same telescoping identity gives

$$
h_j=\sum_{i=0}^{m-2}\min(j,m-j,i+1,m-1-i)\thinspace b_i.
$$

Indeed the coefficient of $b_i$ is $i+1$ minus the positive parts of $i+1-j$ and $i+1-(m-j)$. The $b_i$ are nonnegative by induction, since moving the evaluation point one integer to the right replaces each difference by a tail sum. The kernel is symmetric and concave in $j$, proving both properties. At $j=1$ it gives $\sum_i b_i=f(m-1)$, positive by the Newton expansion for $A$ or by $f=1$. Thus every interior coefficient is at least $h_1$, and the degree is exactly $m-1$.

**Formal verification and credit.** The Lean development verifies both the permutation count and the coefficient theorem. It adapts Alex Chengyu Li's proof under the [MIT license](LICENSE-Li.txt), copyright 2026 Alex Chengyu Li. OpenAI Codex assisted with the adaptation.

## References

1. S. Billey, K. Burdzy and B. E. Sagan, [Permutations with Given Peak Set](https://cs.uwaterloo.ca/journals/JIS/VOL16/Billey/billey2.html), *Journal of Integer Sequences* **16** (2013), article 13.6.1.
2. A. C. Li, [Reflected Newton Transforms and Concavity of Peak-polynomial Coefficients](https://doi.org/10.2139/ssrn.7435858), preprint (2026). [Archived Lean proof](https://doi.org/10.5281/zenodo.22661864).
