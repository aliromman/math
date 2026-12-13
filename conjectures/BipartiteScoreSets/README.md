# Proof of Pirzada, Naikoo and Chishti’s Conjecture 2.1 on bipartite score sets

Every finite nonempty set of positive integers is the score set of an oriented bipartite graph. If the largest requested score is $M$, one part can have at most $\lfloor M/2\rfloor+1$ vertices, all of score $M$. This bound is sharp. Pirzada, Naikoo and Chishti [1] proved the existence assertion for several classes of sets, including those of size at most three.

## A reduction to a sum of integers

An oriented bipartite graph has two nonempty parts. Each cross pair admits one arc in either direction or no arc. The score of a vertex is the size of the opposite part plus outdegree minus indegree. Equivalently, each pair divides two points between its members. The winner takes both, and an absent arc gives each vertex one point.

Fix a requested set $S$ with maximum $M$. Take $n$ vertices on the right. Each left vertex of score $a$ contributes $2n-a$ points to the right. It suffices to choose a list of scores from $S$, including every $a<M$ in $S$, whose contributions lie in $[0,2n]$ and sum to $nM$.

Indeed, distribute those contributions one point at a time in cyclic order among the right vertices, continuing where the previous left vertex stopped. Each contribution spans at most two turns, so each pair gives the right vertex zero, one or two points. This determines its orientation or absence. The total gives every right vertex exactly $M$ points. Since $nM>0$, the list is nonempty.

## Choosing the contributions

**Odd maximum.** Take $n=(M+1)/2$ and include each requested $a<M$ once. The contributions $M+1-a$ are distinct integers from $2$ through $M$, with sum at most $M(M+1)/2=nM$. Fill the balance with ones, using score $M$.

**Even maximum.** Write $M=2h$. Let $D$ consist of the deficits $M-a$ for requested scores $a<M$. Among $1,\ldots,M-1$, let $k$ be the number of missing deficits and $T$ their sum. Thus

$$
|D|=M-1-k,\qquad \sum_{d\in D}d=h(M-1)-T.
$$

If $T<h$, set $n=h$. Each deficit equals its contribution. Using each once leaves $h+T$ points to allocate. This integer lies between $1$ and $M-1$ and exceeds the sum of all missing deficits. It must belong to $D$, so include it again.

If $T\ge h$, set $n=h+1$. Each deficit $d$ now contributes $d+2$. After one copy of each, the balance is

$$
R=nM-\sum_{d\in D}(d+2)=T+2k+2-h\ge 2k+2.
$$

Score $M$ contributes two, so any even balance is possible. If $R$ is odd then $\sum_{d\in D}d$ is odd, since $nM$ is even. The least odd $d\in D$ satisfies $d\le2k+1$, because all smaller positive odd numbers are missing. Repeat its contribution $d+2\le2k+3\le R$, then finish with twos.

Finally take $S=\lbrace M\rbrace$. If $2n\le M$, every left vertex would need at least all available points to attain $M$. This leaves none for the right vertices, a contradiction. Thus $n\ge\lfloor M/2\rfloor+1$ in this case.

Lean verifies the cyclic allocation, both parity cases, the uniform right scores and the singleton lower bound. AI assistance contributed to the construction and formal proof.

## Reference

1. S. Pirzada, T. A. Naikoo and T. A. Chishti. [Score sets in oriented bipartite graphs](https://www.emis.de/ft/50074#page=10). *Novi Sad Journal of Mathematics* **36** (1) (2006), 35–45, Conjecture 2.1, p. 44.
