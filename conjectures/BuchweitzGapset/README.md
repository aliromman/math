# Solution to Questions 4.1 and 4.2 of Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio on Buchweitz sets

**Abstract.** A numerical semigroup of genus 41 has Buchweitz set $\lbrace2,4\rbrace$. Its excess over the Buchweitz bound takes the consecutive values $1,0,1$. Thus the obstruction orders need not form an interval and the excess need not be unimodal, even for gapsets.

## Two questions about iterated sumsets

For a finite set $A\subseteq\mathbb Z$, let $nA$ consist of sums of exactly $n$ elements of $A$, with repetitions allowed. Define

$$
\beta_A(n)=|nA|-(2n-1)(|A|-1),\qquad
\mathcal B(A)=\lbrace n\ge2:\beta_A(n)>0\rbrace.
$$

When $A$ is the gapset of a numerical semigroup, any order in $\mathcal B(A)$ obstructs the semigroup from being Weierstrass by Buchweitz's criterion. Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio ask whether $\mathcal B(A)$ must be an interval and whether the excess is unimodal on the positive orders. Even weak unimodality requires $\beta_A(j)\ge\min(\beta_A(i),\beta_A(k))$ whenever $1\le i\le j\le k$.

**Theorem.** Both properties fail for the gapset

$$
G=[1,35]\cup\lbrace42,46,65,66,70,71\rbrace,
$$

where intervals denote integers. Its complement in the nonnegative integers contains zero and is closed under addition, since the least positive nongap is 36 and $36+36>71$.

## Counting from the upper end

Reflecting each gap $g$ to $71-g$ reflects the whole sumset about $71n/2$, preserving cardinality. The reflected set is

$$
[36,70]\cup P,\qquad P=\lbrace0,1,5,6,25,29\rbrace.
$$

For $n\ge2$, sums using the interval fill $[36,70n]$. For two terms use $[36,70]+0$, then $70+1$, then $[36,70]+[36,70]$. Adding another summand, either zero or an element of the interval, extends the upper end by 70 without creating a gap.

It remains to count sums below 36. At most one term can be 25 or 29. The other choices are exactly $\lbrace0,1\rbrace+\lbrace0,5\rbrace$. Thus with $D_r=\bigcup_{i=0}^r[5i,5i+r]$ the low sums are

$$
[0,35]\cap\bigl(D_n\cup(25+D_{n-1})\cup(29+D_{n-1})\bigr).
$$

Counting these short intervals and adding $70n-35$ gives the following values.

| $n$ | Low sums | $\lvert nG\rvert$ | $40(2n-1)$ | $\beta_G(n)$ |
| --- | ---: | ---: | ---: | ---: |
| 2 | 16 | 121 | 120 | 1 |
| 3 | 25 | 200 | 200 | 0 |
| 4 | 36 | 281 | 280 | 1 |

For $n\ge5$, the inclusion $nG\subseteq[n,71n]$ gives $|nG|\le70n+1\le40(2n-1)$. Therefore $\mathcal B(G)=\lbrace2,4\rbrace$, with a strict valley at order three. The same example settles both the general questions and their restrictions to numerical semigroups.

**Formal verification.** Lean checks the gapset condition, the exact obstruction set and the strict valley for this gapset. OpenAI Codex assisted with the construction and proof.

## Reference

S. Eliahou, J. I. García-García, D. Marín-Aragón and A. Vigneron-Tenorio, [The Buchweitz Set of a Numerical Semigroup](https://doi.org/10.1007/s00574-022-00322-8), *Bulletin of the Brazilian Mathematical Society, New Series* **54** (2023), article 4, Definition 1.1 and Questions 4.1–4.2.
