# Proof of Billey, Fahrbach and Talmage’s Conjecture 6.5 on real-rooted peak polynomials

**Abstract.** We classify the real-rooted peak polynomials. Billey, Fahrbach and Talmage gave factorizations for six families. We prove the converse by examining the last gaps between peaks. A large gap forces a violation of midpoint log-concavity. A long string of gaps of two instead violates the increase in modulus of a real-rooted polynomial along a vertical line. In every real-rooted case the roots are integers.

## The classification

An interior position $i$ of a permutation is a peak if $\pi_{i-1}<\pi_i>\pi_{i+1}$. A finite set $S$ is admissible if its entries are at least two and no two are consecutive. For $n>\max S$ the number of permutations of $[n]$ with peak set exactly $S$ is $2^{n-|S|-1}p_S(n)$. We take $\max\varnothing=0$.

**Theorem (Conjecture 6.5).** For nonempty admissible $S$, every complex zero of $p_S$ is real precisely in the following cases.

* $S$ is $\lbrace2\rbrace$, $\lbrace2,4\rbrace$, $\lbrace3\rbrace$ or $\lbrace3,5\rbrace$.
* $S=A\cup\lbrace c+3\rbrace$ or $S=A\cup\lbrace c+3,c+5\rbrace$, for a nonempty admissible $A$ with $c=\max A$.

Every zero in these cases is an integer. The empty set contributes the additional polynomial $p_\varnothing=1$.

Read the peak positions as successive gaps starting at zero. Each gap is at least two. We first express the effect of a final string of gaps in a form independent of the earlier peaks.

## A positive integral for the prefix

Let $A$ be the prefix, $c=\max A$, and $R_c(s)=\prod_{j=1}^c(s+j)$. For $0\le y\le1$ set $u=(1+y)/2$, $v=(1-y)/2$ and $D_s(y)=u^s-v^s$. We claim that for $\operatorname{Re}s>0$,

$$
p_A(c+s)=R_c(s)\langle D_s\rangle,\qquad
\langle G\rangle=\int_0^1 f(y)G(y)\thinspace dy, \tag{1}
$$

where $f$ is nonnegative, nondecreasing and nonzero. For $A=\varnothing$ use $\langle G\rangle=G(1)$ instead.

For nonempty $A$ let $b_j=\nabla^j p_A(c)$, with $\nabla P(x)=P(x)-P(x-1)$. Li's coefficient theorem gives a symmetric concave sequence $b_0,\ldots,b_c$ with zero endpoints and positive interior. Put

$$
W(t)=\frac1{c!}\sum_{j=0}^c b_j\binom cj t^j(1-t)^{c-j}.
$$

Then $W(1-t)=W(t)$ and $W''\le0$, since the Bernstein coefficients of the second derivative are positive multiples of the second differences. The beta integral applied to each term gives

$$
sR_c(s)\int_0^1W(t)t^{s-1}\thinspace dt
=\sum_{j=1}^{c-1}b_j\binom{s+j-1}j=p_A(c+s),
$$

by backward Newton expansion. Integration by parts and symmetry give (1) with $f(y)=W'((1-y)/2)/2$. Concavity and symmetry give its asserted properties.

## Appending gaps

For $S=B\cup\lbrace m\rbrace$ with $m$ the last peak, the Billey–Burdzy–Sagan recurrence is

$$
p_S(x)=p_B(m-1)\binom{x}{m-1}-2p_B(x)-p_{B\cup\lbrace m-1\rbrace}(x),
$$

where inadmissible sets give zero. Each peak position is a root. Indeed, the count extends to length $m$ by splitting off the first $m-1$ positions in the recurrence, and no permutation of length $m$ can peak at its last position. Earlier peaks remain roots by the recurrence since the binomial vanishes there.

Suppose the current last peak is $c+a$, with $a=0$ initially. After division by $R_c(s)$, appending a gap $g$ replaces the integrand $F(s)$ by

$$
-2\mathbf1_{g\ \mathrm{even}}F(s)+
\sum_{j=a+1}^{a+g-1}(-1)^{a+g-1-j}\binom{s}{j}F(j). \tag{2}
$$

This follows by iterating the recurrence from the forbidden gap one and using $R_c(j)\binom{c+s}{c+j}=R_c(s)\binom sj$. We start with $F(s)=D_s(y)$. The same update applies to the averages.

## The short endings

Let $B_r(x)$ denote the polynomial for the peaks $2,4,\ldots,2+2r$, and let $E_r(x)=\prod_{j=1}^{r+1}(x-2j)$. For $0\le r\le3$, applying the recurrence gives

| $r$ | $B_r(x)/E_r(x)$ |
| --- | --- |
| 0 | $1$ |
| 1 | $(x+3)/6$ |
| 2 | $(x^2+2x+5)/30$ |
| 3 | $(17x^3-17x^2+87x+105)/2520$ |

For a gap of three followed by $r$ twos, $D_1=D_2=y$ makes the first update $ys(s-3)/2$. The successive gap-two updates give

$$
p_S(c+s)=\frac{\langle y\rangle}{2}R_c(s)s B_r(s-1).
$$

Indeed $\binom{s}{j}j=s\binom{s-1}{j-1}$ shifts every subsequent update by one. These identities initially hold on the positive axis and hence as polynomial identities.

Only the first two rows split over the reals. For the quadratic in row two the modulus decreases from $-1$ to $-1+i$, and for the cubic in row three it decreases from $1$ to $1+2i$, by substitution. Each real linear factor has nondecreasing modulus on such a vertical segment. This proves the classification for these endings, including the cases starting at zero. We now exclude every other ending.

## A gap of at least four

Suppose the suffix is $h$ followed by $r$ twos, $h\ge4$, $0\le r\le3$. Write $H_r(s)=p_S(c+s)/R_c(s)$, and $D(s)=\langle D_s\rangle$. For integers $1\le k<h$,

$$
H_r(k)=-(-2)^r D(k).
$$

For $r=0$ use the binomial theorem in (2) and $1-u=v$, $1-v=u$. Each further update simply multiplies by $-2$ at these integers. We need a sign assertion also **between** the integers,

$$
(-1)^{r+1}H_r(s)>0\qquad(h-3\le s\le h-1). \tag{3}
$$

We prove (3) below. First put $s=h-2$. If $p_S$ had only real roots, remove its factor at $c+h$ and, for nonempty $A$, its factor at $c$. The remaining polynomial has no zero on $[c+s-1,c+s+1]$ by (3). The logarithm of its absolute value is concave there, as is seen separately for each linear factor. Midpoint concavity and the three integer values therefore require

$$
\frac{p_A(c+s)^2}{p_A(c+s-1)p_A(c+s+1)}
\ge\frac43\frac{s^2}{s^2-1}. \tag{4}
$$

The factor $4/3$ comes from distances $3,2,1$ to $c+h$, and the other from distances $s-1,s,s+1$ to $c$. With empty prefix the second factor is absent and the left side is one, already impossible.

For nonempty $A$ and $s\ge3$, Cauchy–Schwarz makes the moments of $W$ log-convex. The left side of (4) is consequently at most

$$
\frac{s}{s-1}\frac{s+c}{s+c+1}<\frac{4s^2}{3(s^2-1)}.
$$

At $s=2$, use $D_1=D_2=y$ and $D_3=(3y+y^3)/4$. Since $f$ and $y^2$ are increasing, their covariance under the probability density $2y$ is nonnegative. Thus $\langle y^3\rangle\ge\langle y\rangle/2$. The ratio from $R_c$ is at most $3/2$, so (1) bounds the left side by $(3/2)(8/7)=12/7<16/9$. This contradicts (4).

### Proof of the sign for $4\le h\le9$

Here are details of a finite rational calculation. On $j\le s\le j+1$ with $j=h-3$ or $h-2$, write $s=j+x$ and $t=y^2$. We have $D_s\ge D_{j+1}$. Indeed $u^s-v^s$ is log-concave in $s$ for $0<y<1$, and $D_j-D_{j+1}=uv(u^{j-1}-v^{j-1})\ge0$. The endpoints follow by continuity.

Apply (2) with the indicated suffix, multiply by $(-1)^{r+1}$ and divide by $y>0$. The sole nonpolynomial term is a nonnegative multiple of $D_s/y$, because its coefficient before division is zero for odd $h$ and $2^{r+1}$ for even $h$. Replace $D_s$ there by $D_{j+1}$, using at every positive integer $k$

$$
D_k/y=2^{1-k}\sum_{2i+1\le k}\binom{k}{2i+1}t^i.
$$

This yields a lower polynomial $\sum a_{il}x^it^l$. For each $h$, the minima of the rectangular sums $\sum_{i\le I,l\le L}a_{il}$ over all coefficient indices, the two choices of $j$ and $0\le r\le3$, are as follows.

| $h$ | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum | $1/2$ | $1/2$ | $1/8$ | $31/192$ | $1/32$ | $191/3840$ |

To reproduce the table expand each $\binom{j+x}k$ from 1 by multiplying successively by $(j+x-i)/(i+1)$ for $0\le i<k$. Sum the coefficient array first down columns and then across rows. The polynomial is a convex combination of these partial sums on the unit square. In each variable of degree $d$ the weights are $(1-x)x^i$ for $i<d$ and $x^d$ for the last index. This proves (3) after averaging.

### Proof of the sign for $h\ge10$

Put $B=|\binom{s-2}{h-2}|$. Truncating the binomial expansion of $(1-u)^s-(1-v)^s=-D_s$ at degree $h-1$ in (2) gives

$$
|H_0(s)+D(s)|\le B D(s).
$$

Indeed $D_k/k\le D_s/s$ for $k\ge s$ by integrating powers on $[v,u]$. For $k\ge h$ the absolute tail is bounded by telescoping, since

$$
\frac{k}{s}\left|\binom sk\right|=
\left|\binom{s-2}{k-2}\right|-\left|\binom{s-2}{k-1}\right|.
$$

The endpoint $u=1$ follows by continuity. For $C_i=H_i(h+2i+1)$ the next update is

$$
H_{i+1}(s)=\binom{s}{h+2i+1}C_i-2H_i(s).
$$

The $C_i$ are positive by (1) applied to the extended peak sets. At $h+1$ the first gap gives $C_0=(h+1)D(h)-2D(h+1)$ by the binomial theorem. Evaluating each further update one step beyond the new peak and dropping its negative term yields

$$
C_i\le\frac{(h+2i+1)!}{2^i h!}D(h).
$$

Now $sD(h)\le hD(s)$, so $|\binom sh|D(h)\le B D(s)$. Divide the recurrence by $(-2)^{i+1}$ and write $\delta=h-s$. The total error relative to $D(s)$ satisfies

$$
\frac{|H_r(s)/(-2)^r+D(s)|}{D(s)}
\le B\left(1+\sum_{i=0}^{r-1}\frac{\prod_{k=0}^{2i}(\delta+k)}{2\cdot4^i}\right).
$$

To see this is below one, put $n=h-2\ge8$. The product $B=\prod_{j=1}^n|1-\delta/j|$ is at most $(\delta-1)(2-\delta)/n\le1/32$ for $1\le\delta\le2$. For $2\le\delta\le3$ it is at most $(\delta-1)(\delta-2)(3-\delta)/(n(n-1))\le1/112$. These follow by bounding the factors after the first two or three by $1-1/j$ or $1-2/j$, respectively. The parenthesis is at most $55/2$ and $355/4$ on the respective intervals, by substituting $r=3$ and the right endpoint. This proves (3).

## Four terminal gaps of two

It remains to exclude four final twos after a nonempty prefix. In the case of an empty prefix and exactly four twos we already used the last row of the table for $B_r$. Let $K(s,y)$ be the result of applying (2) four times with $g=2$, starting at $D_s$. With $z=1+5i/2$, we use

$$
K(1,y)=8y,\qquad
|K(z,y)|\le24y\quad(0\le y\le1/2),\qquad
|K(z,y)|\le14y\quad(1/2\le y\le1). \tag{5}
$$

At most one quarter of $\int_0^1yf(y)\thinspace dy$ lies below $1/2$, by monotonicity of $f$. Hence $|\langle K(z,y)\rangle|/\langle K(1,y)\rangle\le33/16$. Also

$$
\left|\frac{R_c(z)}{R_c(1)}\right|^2
=\prod_{j=2}^{c+1}\left(1+\frac{25}{4j^2}\right)\le25.
$$

For the last bound the product through $j=21$ is at most $25(1-7/22)$ by multiplication. For $c\ge20$ the upper bound $25(1-7/(c+2))$ propagates by multiplying by the next factor.

The five prescribed roots $c,c+2,c+4,c+6,c+8$ contribute a modulus ratio from $c+1$ to $c+z$ of

$$
\prod_{j=0}^4\frac{|z-2j|}{|1-2j|}>11
$$

by squaring. But the entire polynomial has ratio at most $5(33/16)<11$. The remaining factor therefore decreases in modulus along a vertical segment, impossible if all its roots are real.

### Verification of the two kernel estimates

At 1 the first update gives $-y$ and the next three multiply by $-2$. At $z$ write $K(z,y)=16D_z+yQ(y^2)$, where $Q$ is a polynomial of degree at most three obtained by (2) at $a=0,2,4,6$. Only integer powers in $D_1,D_3,D_5,D_7$ enter the correction. Write $T_N(w)=\sum_{j<N}\binom zj w^j$. The coefficients have modulus at most four, by checking the first three and using the successive ratio $|z-j|/(j+1)$ thereafter. Thus for $|w|\le1/2$ the truncation error is at most $8|w|^N$.

For $y\le1/2$ approximate $K$ by $yL(y^2)$, and for $y\ge1/2$ use $v=(1-y)/2$ and approximate $K+16v^z$ by $U(v)$, where

$$
L(y^2)=Q(y^2)+16T_{12}(-1/2)\frac{T_{12}(y)-T_{12}(-y)}{y},
$$

$$
U(v)=16T_6(-v)+(1-2v)Q((1-2v)^2).
$$

The first error is at most $y$, by the truncation bound, $|2^{-z}|=1/2$ and $|T_{12}(y)-T_{12}(-y)|\le16y$. The second is at most $128v^6$. The remaining two polynomial inequalities on $0\le t\le1/4$ are

$$
|L(t)|\le23,\qquad |U(t)|\le111/8-44t.
$$

For an exact check, form each squared right side minus the squared modulus and substitute $t=x/4$. In degrees $d=10$ and $14$ respectively, if the resulting coefficients are $a_j$, all the rational sums $\sum_{j=0}^i\binom{d-j}{i-j}a_j$ for $0\le i\le d$ are positive. These are the coefficients of $x^i(1-x)^{d-i}$ in the expansion obtained by multiplying $x^j$ by $(x+1-x)^{d-j}$. Thus both inequalities hold. Adding the errors gives $24y$ on the lower half and $111/8-44v+128v^6+16v\le14y$ on the upper half, proving (5).

Every gap list either has four terminal twos after a nonempty prefix, consists of at most four twos, or ends in a gap of at least three followed by at most three twos. The preceding arguments therefore complete the classification.

**Formal verification.** Lean proves the classification and integrality for nonempty admissible sets, the empty-set extension and the equivalent assertion about complex zeros. It verifies the finite sign tests and the complex kernel estimates. The coefficient proof adapts Li's MIT-licensed sources. Discovered using GPT-6.2 Astra.

## References

1. S. Billey, K. Burdzy and B. E. Sagan, [Permutations with Given Peak Set](https://cs.uwaterloo.ca/journals/JIS/VOL16/Billey/billey2.html), *Journal of Integer Sequences* **16** (2013), article 13.6.1.
2. A. C. Li, [Reflected Newton Transforms and Concavity of Peak-polynomial Coefficients](https://doi.org/10.2139/ssrn.7435858), preprint (2026). [Archived Lean proof](https://doi.org/10.5281/zenodo.22661864).
3. S. Billey, M. Fahrbach and A. Talmage, [Coefficients and roots of peak polynomials](https://doi.org/10.1080/10586458.2015.1051193), *Experimental Mathematics* **25** (2016), 165–175, §3.2 and Conjecture 6.5.
