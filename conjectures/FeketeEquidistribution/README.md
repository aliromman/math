# Disproof of the odd-index case of Chidambaram, Mináč, Nguyen and Tân’s Conjecture 2.11

**Abstract.** The Fekete polynomial of the odd squarefree integer $1{,}122{,}987$ has the cyclotomic factor $\Phi_{63}$, although its exponents have unequal frequencies in two admissible residue classes modulo $63$. Cancellation takes place independently in triples of classes.

## A converse to equidistribution

For a positive squarefree integer $n$, put

$$
F_n(X)=\sum_{0\le a<n,\ \gcd(a,n)=1}X^a.
$$

For $d>1$ with $d\nmid n$, write $c(r)$ for the number of integers $1\le a\le n$ coprime to $n$ and congruent to $r$ modulo $d$. For $n>1$ this counts the exponents of $F_n$. A residue $r$ is admissible if $\gcd(r,\gcd(n,d))=1$.

Chidambaram, Mináč, Nguyen and Tân [1, Proposition 2.9] prove that equal frequencies on the admissible classes imply $\Phi_d\mid F_n$. Conjecture 2.11 asks for the converse. Their own Example 2.5 implies an even counterexample. Indeed $F_6=X+X^5=X\Phi_8$, but the admissible classes $1$ and $3$ modulo $8$ have counts one and zero. We show that the converse also fails for odd $n$.

## An odd squarefree counterexample

Take $n=3\cdot37\cdot67\cdot151=1{,}122{,}987$ and $d=63$. The four factors are distinct primes and $\gcd(n,d)=3$. The following table gives all $63$ frequencies.

| Condition on $r\bmod21$ | $c(r)$ |
| --- | ---: |
| A multiple of $3$ | 0 |
| $1,2,5,7,10,11$ | 16,972 |
| All other residues | 16,971 |

Here is a short way to reproduce the table. For each of the sixteen divisors $m\mid n$, write $n/m=63q_m+s_m$ with $0\le s_m<63$. Put $h_m=\gcd(m,63)$. In a block of $63$ consecutive indices $j$, the congruence $mj\equiv r\pmod{63}$ has $h_m$ solutions if $h_m\mid r$ and zero otherwise. Inclusion–exclusion over the four primes thus gives

$$
c(r)=\sum_{m\mid n}\mu(m)\left(q_m h_m\mathbf1_{h_m\mid r}
+\sum_{j=1}^{s_m}\mathbf1_{mj\equiv r\pmod{63}}\right).
$$

Substitution for $0\le r<63$ gives the three rows above. In particular $c(1)\ne c(4)$, although both classes are admissible.

Let $z$ be a primitive root of unity of order $63$. Since $c(r)$ has period $21$, grouping equal frequencies gives

$$
F_n(z)=\sum_{r=0}^{20}c(r)z^r(1+z^{21}+z^{42})=0.
$$

Indeed $z^{21}$ has order three. The minimal polynomial of $z$ is $\Phi_{63}$, so $\Phi_{63}\mid F_n$ in $\mathbb Z[X]$. The factor only requires the cancellation exhibited here. The counts in different triples need not agree.

Lean verifies the inclusion–exclusion calculation, the period, cyclotomic divisibility and the two unequal counts. It also checks the even example separately. The odd witness was discovered using GPT-6.2 Astra.

## Reference

1. S. Chidambaram, J. Mináč, T. T. Nguyen and N. D. Tân. [Fekete polynomials of principal Dirichlet characters](https://arxiv.org/abs/2307.14896). *Journal of Experimental Mathematics* **1** (2025), 51–93, Example 2.5, Proposition 2.9 and Conjecture 2.11.
