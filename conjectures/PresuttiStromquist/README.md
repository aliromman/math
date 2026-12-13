# Disproof of Presutti and Stromquist’s Conjecture 10.1 on the proposed packing-density optimizer for 2413

**Abstract.** No member of Presutti and Stromquist's two-bubble family maximizes the packing rate of $2413$. At the southeast corner of a recursive rectangle a sampled point loses all opportunities to participate in copies internal to that rectangle. A first variation shows that an optimal measure cannot have such a corner. Independently, an explicit rational measure has rate at least $118609967629/1132462080000$, exceeding the proposed numerical estimate.

## The packing experiment

Let $\mu$ be a Borel probability measure on the unit square. Sample four points independently and order them by increasing horizontal coordinate. A copy of $2413$ requires strict horizontal inequalities and vertical coordinates satisfying

$$
y_3<y_1<y_4<y_2.
$$

Ties fail the test. Write $D(\mu)$ for the probability of a copy. Equivalently it is 24 times the probability that the four labeled samples already occur in this order. Conjecture 10.1 of Presutti and Stromquist proposes that an optimizer within a particular recursive family is optimal among all such measures.

**Theorem.** Every probability measure satisfying the two-bubble recurrence below, with $0<u<v<1/2$ and $J\ge0$, fails to maximize $D$. Moreover there is a probability measure on the square with

$$
D(\mu)\ge\frac{118609967629}{1132462080000}
=0.104736370182920385\ldots.
$$

The rational bound exceeds the estimate $0.10473602526603545\ldots$ in the body of the chapter. The disproof of optimality for the whole family is independent of numerical estimates.

## A necessary condition at a support point

For fixed $p$ let $H(p)$ be the probability that $p$ together with three independent samples forms a copy. For $\mu_\epsilon=(1-\epsilon)\mu+\epsilon\delta_p$, conditioning on the number of samples taken from the point mass gives

$$
D(\mu_\epsilon)=(1-\epsilon)^4D(\mu)+4\epsilon(1-\epsilon)^3H(p).
$$

Two or more samples from the point mass force ties. Thus at a maximum the right derivative at zero gives $H(p)\le D(\mu)$ for every $p$ in the square. Since $\int H\thinspace d\mu=D(\mu)$, equality holds almost everywhere.

If both coordinate lines through $c$ have zero mass, $H$ is continuous at $c$. For almost every triple, all comparisons with $c$ persist under small movements of $c$, and dominated convergence applies. Thus $H(c)=D(\mu)$ whenever $c$ also lies in the support.

## The corner obstruction

Suppose an open rectangle $R$ has the property that almost every sample either lies in $R$ or lies strictly outside both closed coordinate projections of $R$. Let $c$ be its southeast corner. The coordinate lines through $c$ have zero mass. Suppose also that $c$ lies in the support and four samples have positive probability of forming a copy entirely inside $R$.

![A copy of 2413 inside an isolated rectangle and an exterior segment approaching its southeast corner.](diagram.svg)

For $q\in R$ compare the contributions to $H(q)$ and $H(c)$ from the same three samples.

* If all are outside, comparisons with $q$ and $c$ agree.
* If one or two are inside, the points in the closed rectangle form a block of two or three consecutive positions with consecutive ranks. Inspection of $2413$ shows it has no such block.
* If all are inside, $c$ comes last horizontally and first vertically, whereas the last entry of $2413$ has rank three. Thus $c$ contributes nothing. The corresponding contribution for $q$ has strictly positive integral over $R$ by hypothesis.

Hence $H(q)\ge H(c)$ on $R$, with strict inequality on a set of positive measure. This contradicts the necessary condition for an optimum.

## The two-bubble recurrence

Write $b(t)=(1/4+t/2,(1-t)/4)$. For $l<r$ let $R(l,r)$ be the open rectangle with opposite corners $b(l),b(r)$, and insert a copy of $\mu$ there by increasing affine rescaling in each coordinate. The recurrence takes the following three contributions and adds their four quarter-turns about the center of the square, including the original orientation.

* On $b(t)$, $v<t<1-v$, use density with respect to $dt$ equal to

$$
\frac14\left(1+\frac{t-1/2}{\sqrt{(t-1/2)^2+3/2+4J}}\right).
$$

* Insert a rescaled copy of mass $u/2$ at $R(1-u,1)$.
* Insert a rescaled copy of mass $(v-u)/2$ at $R(u,v)$.

These linear masses follow from the distribution function in equation (34) and the fourth powers in the packing formula on p. 316. The parenthesis on p. 315 squares the masses. The argument requires only this recurrence with the linear masses, so it also applies with the chapter's extra joining and integral conditions.

The central lines lie inside the open square and the total recursive mass is $2v<1$. Thus the boundary mass is at most $2v$ times itself, hence zero. Consequently the copies give full mass to their open rectangles. For $R=R(u,v)$ the other pieces avoid both coordinate projections. On the bottom side their parameters exceed $v$, placing them to the right and below. The two side rotations lie outside the middle half horizontally and inside it vertically. The top rotation lies above the middle half vertically, and its reflected parameter intervals $(v,1-v)$, $(0,u)$ and $(1-v,1-u)$ miss $(u,v)$.

The southeast corner $b(v)$ belongs to the support because the central density is strictly positive just beyond $v$. An optimal measure must have positive rate, as four equal atoms in order $2413$ already do. The copy in $R$ would then supply a positive internal contribution of at least $((v-u)/2)^4D(\mu)$. The corner obstruction excludes optimality.

## A rational lower bound

The following integer data specify the measure completely. Use a square of side $M=230400$, include all four rotations of each listed point with its weight, and divide both coordinates by $M$. The quarter-turn is $(x,y)\mapsto(M-y,x)$.

For each triple $(l,h,w)$ in

$$
(21,38,28),\quad(38,60,40),\quad(60,82,48),\quad(82,99,40),
$$

take $j=0,\ldots,31$, put $b=96l+(h-l)(3j+1)$ and give $(57600+10b,5(11520-b))$ weight $w$. For each $(l,h)=(20,21),(100,120)$ and each $(i,j)=(1,2),(2,4),(3,1),(4,3)$ add the point

$$
\bigl(57600+960l+192(h-l)i,\ 480(120-h)+96(h-l)j\bigr)
$$

of weight $32(h-l)$. This gives 544 points of total weight $W=30720$. The 544 horizontal coordinates are distinct, as are the 544 vertical coordinates. Normalize the weights by $W$.

For a reproducible count, sort by horizontal coordinate and fix the first and fourth points of a potential copy, with heights $y_1<y_4$. Scan the intervening points from left to right, accumulating the weight above $y_4$. Each time a point lies below $y_1$, multiply its weight by this accumulated weight. Sum these products and multiply by both endpoint weights. Summing over endpoints gives $S=3\thinspace 886\thinspace 611\thinspace 419\thinspace 267\thinspace 072$. Accounting for the 24 labelings gives the asserted lower bound $24S/W^4$. The exact optimal rate remains undetermined.

**Formal verification.** Lean checks the variation, support condition, rectangle separation and failure of optimality. It certifies the rational lower bound independently by subdividing boxes and counting only strict comparisons valid throughout them. Discovered using GPT-6.2 Astra.

## Reference

C. B. Presutti and W. Stromquist, [Packing rates of measures and a conjecture for the packing density of 2413](https://doi.org/10.1017/CBO9780511902499.015), in S. Linton, N. Ruškuc and V. Vatter (eds.), *Permutation Patterns*, Cambridge University Press (2010), §10, pp. 315–316.
