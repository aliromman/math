# Solution to Beideman, Bowen and Müyesser’s Question 3 on selective compounds

**Abstract.** Add a Nim heap of size $k$ to an impartial position of depth $d$. If a move may affect either component or both, the Grundy value is $k+d$ as soon as $k\ge\lfloor d^2/4\rfloor$. This threshold is best possible at every depth, with no restriction on branching.

Beideman, Bowen and Müyesser [1, Question 3] asked which positions eventually attain this upper bound. Their Theorem 2 gives a quadratic sufficient condition for disjoint sums of Nim heaps. We show that finite depth alone suffices.

## How long can a deficit last?

Let $d$ be the maximum length of a play from $A$. A move from $(A,k)$ either reduces $k$ alone or moves to an option $B$ of $A$ and leaves any heap $j\le k$. Write $F_A(k)$ for the least nonnegative integer missing from the Grundy values of these options.

**Theorem.** For every $A$ of finite depth $d$,

$$
F_A(k)=k+d\qquad\text{if }k\ge\lfloor d^2/4\rfloor.
$$

Induction on $k+d$ gives $F_A(k)\le k+d$, since each move reduces the sum. Increasing $k$ by one preserves every old option and adds the old position. Thus $F_A$ increases strictly and the offset $F_A(k)-k$ never decreases.

We prove a stronger assertion by induction on $d$. If the offset $r=F_A(k)-k$ is less than $d$, then some integer $m$ satisfies

$$
1\le m\le r+1,\qquad k+1\le m(d-m).
$$

At depth zero there is no deficit. Otherwise choose an option $B$ of depth $d-1$. Its strictly increasing sequence omits at most $d-1$ nonnegative integers, since $F_B(j)\le j+d-1$. If it omits all of $F_A(0),\ldots,F_A(k)$, take $m=1$.

Otherwise take the largest $i\le k$ with $F_A(i)=F_B(j)$ for some $j$. Necessarily $j>i$, since otherwise the equal value would be available by a move. Put $s=F_B(j)-j$. Monotonicity of the offset gives $s+1\le r<d$. Exactly $s$ omissions of $B$ lie below the shared value. The next $k-i$ entries of $A$ must fit among the remaining omissions, so $k-i\le d-1-s$.

Induction at $(B,j)$ gives $j+1\le m(d-1-m)$ with $1\le m\le s+1$. Consequently

$$
k+1\le j+1+d-2-s\le(m+1)(d-1-m).
$$

Since $m+1\le r+1$, this proves the assertion. The largest integer product with factors summing to $d$ is $\lfloor d^2/4\rfloor$, proving the theorem.

## Sharpness

Start with a Nim heap of size $q$ and add positions $A_1,\ldots,A_p$ above it, writing $A_0$ for the heap. From $A_i$ allow a move to $A_{i-1}$ or to any ordinary heap of size less than $i-1$. The depth is $q+i$. For $i\ge1$ we claim

$$
F_{A_i}(k)=k+i-1\quad(k<iq),\qquad F_{A_i}(k)=k+i+q\quad(k\ge iq).
$$

Two ordinary heaps have value equal to their total, since any smaller total is reachable. Now induct on $i$, and within each row on $k$. The small heaps force offset at least $i-1$ at zero and hence everywhere. By the definition of the least missing value, every integer from zero through $k+i-2$ therefore occurs among the options. For $k<iq$, neither smaller entries of this row nor the small heaps supply $k+i-1$. The preceding row also misses it. Before $(i-1)q$ its entries at $j\le k$ are at most $k+i-2$, and from that threshold they are at least $iq+i-1$.

For $k\ge iq$, retaining $j=k-q,\ldots,k$ stones on moving to the preceding row supplies every value from $k+i-1$ through $k+i+q-1$. The lower and upper bounds now force equality with $k+i+q$.

Take $p=\lfloor d/2\rfloor$ and $q=d-p$. The first heap size giving equality is exactly $pq$ (also for $p=0$). At depth ten the last deficient value is $F_{A_5}(24)=28$, followed by $F_{A_5}(25)=35$.

**Formal verification.** Lean proves the deficit estimate and saturation for arbitrary finite-depth positions. It constructs the chain for every $p,q$ and verifies the exact threshold. Discovered using GPT-6.2 Astra.

## Reference

1. C. Beideman, M. Bowen and A. Müyesser. [The Sprague-Grundy function for some selective compound games](https://math.colgate.edu/~integers/ug4/ug4.pdf). *Integers* **20** (2020), #G4, §3.1, Question 3.
