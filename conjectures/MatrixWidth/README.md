# Proof of positive recurrence and the stationary tail exponent for Matrix event-graph width

**Abstract.** In the fixed-batch Matrix event graph, let $k$ participants each choose $d$ parents, with $k>d>1$. We prove positive recurrence on widths at least $k$ and determine the stationary upper-tail exponent. Repeated rounds in which all participants choose the same parents give the correct logarithmic cost of reaching a large width.

## The model

At width $u$ each participant independently selects a uniform subset of $d$ distinct tips. The selected tips cease to be tips and $k$ new vertices become tips. If the union of the selections has size $r$, the width changes by $j=k-r$. Jacob and coauthors [1, §VIII.C] asked about recurrence and stationarity. Their Theorem 4(a) already gives the drift needed for Foster’s recurrence criterion. A particular tip survives with probability $(1-d/u)^k$, so the mean increment $k-u(1-(1-d/u)^k)$ tends to $k(1-d)<0$. Bramas [2] treated a related model with Poisson arrivals. We use a stronger drift estimate to determine the tail for a fixed batch.

**Theorem.** For integers $2\le d<k$, the chain on $k,k+1,\ldots$ is positive recurrent and has a stationary distribution. Under every stationary distribution the width $U$ satisfies

$$
\lim_{m\to\infty}\frac{-\log\Pr(U\ge m)}{m\log m}=\frac{d(k-1)}{k-d}.
$$

For example, if $k=3$ and $d=2$, a rise requires all participants to select the same pair. The probability is $\binom u2^{-2}$ and the exponent is four.

## A factorial moment bound

Put $h=k-d$ and $x=u-k$. Choose $1<\beta<d(k-1)/h$ and let $V(x)=((x+1)!)^\beta$. To bound the probability of a given union size choose its elements and then allow arbitrary subsets inside it. This gives

$$
\Pr(r)\le\frac{\binom ur 2^{rk}}{\binom ud^k}=O(u^{r-dk}).
$$

For $0\le j\le h$, the contribution of that jump to the expected ratio $V(x+j)/V(x)$ is $O(u^{-k(d-1)+(\beta-1)j})$. The exponent is largest at $h$, where it equals $\beta h-d(k-1)<0$. Every downward jump gives a ratio at most $(x+1)^{-\beta}$. Thus the expected ratio tends to zero, and the transition operator satisfies $PV\le V/2+D$ for some finite $D$.

From $x=0$ this bounds the expected value of $V$ uniformly in time. The averages of the first $n$ laws are tight since $V$ tends to infinity. A diagonal subsequence converges pointwise to a probability law. Applying $P$ changes each average by the difference of two laws divided by $n$. Each state has finitely many predecessors, so the limit is stationary.

Every union size between $d$ and $\min(u,kd)$ is attainable. Start with $d$ tips and add up to $d$ new ones per participant, filling from existing tips. In particular both unit jumps are possible wherever their endpoints exist. Write $\pi$ for any stationary law in the coordinate $x=u-k$. The unit jumps propagate positive mass from any one state to all others. In a stationary path through time $n$, the events that the last visit to $a$ occurred $t$ steps ago are disjoint for $0\le t\le n$. Their probabilities sum to $\pi(a)\sum_{t=0}^n\Pr_a(T_a^+>t)\le1$, where $T_a^+$ is the first positive return time. This proves positive recurrence.

## Matching the two tail bounds

For $V_M=\min(V,M)$ the drift $PV_M-V_M$ is nonpositive on $V>M$ and at most $D-V/2$ elsewhere. Its stationary mean is zero. Thus $\mathbb E_\pi[V\mathbf1_{V\le M}]\le2D$, and passage to the limit gives

$$
\Pr(U\ge k+x)\le 2D/((x+1)!)^\beta.
$$

By Stirling’s formula the lower limit of the stated ratio is at least $\beta$. Let $\beta$ increase to $d(k-1)/h$.

Conversely the largest jump $h$ occurs exactly when all selections coincide. Its probability is $\binom ud^{1-k}$. Start at width $k$ and make $s=\lceil(m-k)/h\rceil$ such jumps. Every width before the last jump is below $m$, so stationarity gives $\Pr(U\ge m)\ge\pi(0)m^{-sd(k-1)}$, where $\pi(0)$ is the mass at width $k$. Since $s/m\to1/h$, the upper limit is at most the same constant.

**Formal verification.** Lean counts outcomes in the uniform subset model, proves finite mean return at every state and existence of a stationary law, and proves the tail limit in physical width for every such law. Discovered using GPT-6.2 Astra.

## References

1. F. Jacob, C. Beer, N. Henze and H. Hartenstein. [Analysis of the Matrix Event Graph replicated data type](https://doi.org/10.1109/ACCESS.2021.3058576). *IEEE Access* **9** (2021), §§VIII.A–C, Theorem 4(a).
2. Q. Bramas. [The stability and the security of the Tangle](https://doi.org/10.4230/OASIcs.Tokenomics.2019.8). *Tokenomics 2019*, OASIcs **71**, article 8, §3.
