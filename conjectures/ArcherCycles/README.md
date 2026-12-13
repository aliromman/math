# Proof of Archer et al.’s conjecture on cycles avoiding 3412 in one-line form and 213 in cycle form

**Abstract.** Cutting a cycle at its second smallest label reduces the simultaneous avoidance of 213 and 3412 to two recursive classes. The extra class records whether the entries before the value 1 in one-line notation decrease. This yields the algebraic generating function conjectured by Archer, Borsh, Bridges, Graves and Jeske.

## Two ways of reading a cycle

Write an $n$-cycle starting with 1. Its one-line form lists the successors of $1,\ldots,n$ in that order. Let $a_n$ count cycles whose cycle word avoids 213 and whose successor list avoids 3412. Avoidance means that no subsequence has the indicated relative order.

**Theorem.** With the square root of constant coefficient 1,

$$
F(x)=\sum_{n\ge2}a_nx^{n-1}
=\frac{2x}{1-2x+\sqrt{1-4x+4x^3}}.
$$

The initial counts from $n=1$ are $1,1,2,5,13,36,104$. The ordinary series is $x(1+F(x))$. This specifies the shift in the conjectured connection with [OEIS A087626](https://oeis.org/A087626).

## The cut at 2

Write a nonsingleton cycle as $(1,L,2,R)$. Every entry of $L$ exceeds every entry of $R$, since otherwise $u,2,v$ with $u\in L$, $v\in R$ would form 213. Conversely, this separation prevents a crossing 213. We therefore obtain two smaller 213-avoiding cycles $Q=(1,L)$ and $P=(1,R)$ by replacing labels with their increasing ranks. Either may be a singleton. Their sizes determine how to restore the labels.

If $|P|=p$, the new successor list has three pieces. It starts with the first successor of $Q$, continues with the whole list of $P$, and ends with the rest of $Q$. In this description the values of $P$ are relabeled increasingly by $1,3,\ldots,p+1$, those of $Q$ by $2,p+2,\ldots,n$. Indeed, the final edge out of $L$ now points to 2 and the path starting at 2 traverses $R$ before returning to 1.

A 3412 consists of two increasing pairs with the second pair entirely below the first. In a crossing occurrence, no large value from $Q$ can be in the second pair, as that would require both high entries from $Q$ before it and leave no position for a value from $P$. Nor can a large value from the tail of $Q$ be in the first pair, since the remaining tail offers only one value below any value of $P$. The initial entry of $Q$ cannot start a crossing high pair either. It is either 2, with only one smaller value, or larger than every value of $P$.

Thus a crossing must read $u,v,1,2$ with $u<v$ from $P$ before its 1. Conversely any such ascent gives a crossing whenever $Q$ has at least two labels, precisely when its 2 follows $P$. For example, $(1,5,2,3,4)$ has successor list $5,3,4,1,2$.

## Counting the joins

Let $B$ count admissible cycles whose successor list decreases before 1, including the singleton, again with weight $x^{n-1}$. Joining multiplies the two weights by $x$. With $Q$ a singleton any admissible $P$ works. Otherwise $P$ must belong to $B$. Hence

$$
F=x(1+F+FB).
$$

For the join to lie in $B$, a singleton $Q$ requires a singleton $P$, since otherwise the initial 2 precedes a larger entry before 1. A larger $Q$ starts above every entry of $P$, so exactly $P\in B$ is required. Adding the singleton gives $B=1+x(1+FB)$. Subtraction yields $B=1+(1-x)F$, whence

$$
F=x+2xF+x(1-x)F^2.
$$

Solving for the branch of constant term zero gives the stated radical.

**Formal verification.** Lean checks the decomposition from the successor edges, the two counts and the formal series identities over the rationals. OpenAI Codex assisted with the argument and formalization. Pan also uses the cut at 2 and treats a related case with the additional exclusion of 4321.

## References

1. K. Archer, E. Borsh, J. Bridges, C. Graves and M. Jeske, [Cyclic permutations avoiding patterns in both one-line and cycle forms](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p050.pdf#page=42), *Australasian Journal of Combinatorics* **94** (2026), 50–92, §7.
2. J. Pan, [On two conjectures about pattern avoidance of cyclic permutations](https://arxiv.org/abs/2505.02045), 2025, Fact 2.1 and Theorem 3.8.
