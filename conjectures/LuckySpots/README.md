# Proof of Butler, Hadaway, Lenius, Martens and Moats’s Conjecture 13 on lucky spots in parking functions

**Abstract.** We count parking functions for which the car occupying a specified spot requested it. The count is a fixed fraction of all parking functions minus an explicit binomial sum. For a fixed spot the correction has the polynomial form predicted by Butler, Hadaway, Lenius, Martens and Moats. The proof counts the preference lists on each side of the specified spot and cancels the terms arising from earlier vacancies.

## The count

Cars arrive in order, each taking the first unoccupied spot at or after its preferred spot. A preference list of length $n$ in $[1,n]$ is a parking function if all cars park. Spot $j$ is lucky if the car occupying it requested $j$. Let $G(n,j)$ count parking functions with this property.

**Theorem.** For $1\le j\le n$, put $r=n+1-j$. Then

$$
2jG(n,j)=(j+1)(n+1)^{n-1}
-\sum_{h=0}^{j-2}\binom nh j^h r^{n-1-h}.
$$

For $j=1$ the sum is empty, as the first spot must be lucky. For $j\ge2$, the correction to $(j+1)(n+1)^{n-1}/(2j)$ is $r^r f_j(n)$, where

$$
f_j(n)=\frac1{2j}\sum_{h=0}^{j-2}\binom nh j^h(n+1-j)^{j-2-h}.
$$

Every term has degree $j-2$ and positive leading coefficient. Dividing by the total $(n+1)^{n-1}$ and using $(1-j/(n+1))^{n+1-j}\to e^{-j}$ gives the limiting probability

$$
\frac{j+1}{2j}-\frac{e^{-j}}{2j}\sum_{h=0}^{j-2}\frac{j^h}{h!}.
$$

This proves Conjecture 13 for all spots.

## The lucky last spot

Consider a uniform word of length $\ell\ge j$ on $j$ spots arranged in a circle. At arrival $s\le j$ exactly $j-s+1$ spots are free, so the expected number of lucky cars is $(j+1)/2$. By rotation each spot is lucky with probability $K_j=(j+1)/(2j)$. The last spot has the same status on a line, since no car wraps before that spot has filled.

Write $F_i$ for the number of parking functions on $i$ spots, with $F_0=1$. On $i+1$ circular spots, $i$ cars leave one vacancy. By rotation the last spot is vacant in $(i+1)^i/(i+1)$ lists, precisely the valid linear lists on $i$ spots. This gives the total used above for $i\ge1$.

For all $\ell$ define $s_i=j-i-1$, $t_i=\binom\ell i F_i s_i^{\ell-i}$ and

$$
E_j(\ell)=K_j j^\ell-\sum_{i=0}^{\min(\ell,j-2)}t_i K_{s_i}.
$$

For $\ell\ge j$, this counts words filling the first $j$ spots with spot $j$ lucky, allowing excess cars to pass on. Indeed, if the first vacancy is $i+1<j$, exactly $i$ cars prefer earlier spots and park there. The others prefer the $s_i$ later spots and determine the luck of $j$. This case contributes $t_i K_{s_i}$, since $\ell-i\ge s_i$. A vacancy at $j$ itself contributes nothing to luck.

For $\ell<j-1$ the same expression has a useful algebraic value. There are at least two vacancies, so the first-vacancy cases with $i+1<j$ exhaust all words. Counting words and then occurrences of the letter $j$ gives

$$
\sum_i t_i=j^\ell,\qquad
\sum_i t_i\frac{\ell-i}{s_i}=\ell j^{\ell-1}.
$$

Since $\ell-i=(\ell-j+1)+s_i$, substituting $K_s=(1+1/s)/2$ yields

$$
(\ell-j+1)E_j(\ell)=j^\ell/(2j). \tag{1}
$$

## Interleaving and cancellation

Suppose $\ell$ preferences are at most $j$. Their subword must fill the lower block, with $\ell-j$ cars passing into the upper block at its first spot. Success there is independent of arrival order. Indeed, exchanging two successive requests either leaves their first available choices distinct or swaps which car receives the common first choice and which takes the next vacancy. Thus the upper preferences need only park successfully on their own, since the overflow cars can be inserted last and take any free spots.

Of $r^{n-\ell}$ words on a circle of $r$ spots, a fraction $(\ell-j+1)/r$ leave its last spot free, again by rotation. This counts precisely the valid upper subwords on $r-1$ spots. Interleaving gives

$$
G(n,j)=\sum_{\ell=j}^n\binom n\ell E_j(\ell)(\ell-j+1)r^{n-\ell}/r.
$$

Extend the sum to $\ell=0$. Every fixed $i$ term from the subtraction in $E_j$ cancels. After choosing its $i$ positions, the remaining $n-i$ letters have weights $s_i$ and $r$ for the two blocks, with $s_i+r=n-i$. Under these binomial weights the mean of $\ell$ is $i+s_i=j-1$, annihilating $\ell-j+1$.

For the leading term the weights are $j,r$, giving mean $nj/(n+1)$. The extended sum therefore equals $K_j(n+1)^{n-1}$. The term $\ell=j-1$ vanishes. Removing the remaining extra terms by (1) proves the formula.

**Formal verification.** Lean checks the parking process, the count, the rational polynomial of exact degree and the probability limit. OpenAI Codex assisted with the argument and formalization.

## Reference

S. Butler, K. Hadaway, V. Lenius, P. Martens and M. Moats, [Lucky Cars and Lucky Spots in Parking Functions](https://cs.uwaterloo.ca/journals/JIS/VOL29/Hadaway/had3.pdf#page=10), *Journal of Integer Sequences* **29** (2026), article 26.1.1, Conjecture 13.
