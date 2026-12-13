# Disproof of Fang’s Conjecture 5.7 on the length of a most frequent subsequence

**Abstract.** The word $\mathtt{ababacdcdc}$ has a unique most frequent subsequence, $\mathtt{abacdc}$, of length six. Concatenating more blocks on fresh letters gives an unbounded excess over half the word length. A separate fourteen-letter example shows that the proposed cutoff also fails on a binary alphabet.

## A product of frequencies

For words $w,v$ let $f_w(v)$ be the number of increasing choices of positions in $w$ that spell $v$. Fang's Conjecture 5.7 asks whether every word of length $n\ge2$ over a finite alphabet has some maximizer of $f_w$ of length at most $\lceil n/2\rceil$. To refute this, every short candidate must lose, including those that might tie a longer one.

Consider $w=\mathtt{ababa}$. The word $\mathtt{aba}$ occurs at $123,125,145,345$. No other subsequence occurs four times. Indeed, the single-letter counts are three and two, and the two-letter counts for $\mathtt{aa},\mathtt{ab},\mathtt{ba},\mathtt{bb}$ are $3,3,3,1$. The remaining triples spell $\mathtt{aab},\mathtt{baa},\mathtt{abb},\mathtt{bba},\mathtt{aaa},\mathtt{bab}$ once each. Deleting one position gives five distinct four-letter words. The whole word and the empty word each occur once.

If $w_1,w_2$ have disjoint alphabets, every occurring subsequence of $w_1w_2$ splits uniquely as $v_1v_2$ according to its letters' alphabets. Choices of positions in the two blocks are independent, so

$$
f_{w_1w_2}(v_1v_2)=f_{w_1}(v_1)f_{w_2}(v_2).
$$

Thus unique maximizers concatenate. Taking $\mathtt{ababa}$ and $\mathtt{cdcdc}$ gives the claimed length-six maximizer with frequency $4^2=16$. In general, $r$ copies of the block on disjoint pairs of letters yield a word of length $5r$ whose unique maximizer has length $3r$ and frequency $4^r$. The excess $3r-\lceil5r/2\rceil=\lfloor r/2\rfloor$ is unbounded.

## Two letters suffice

For the binary word $w=\mathtt{ababaaabbbabab}$ the following are the exact maxima.

| Candidates | Maximizer | Frequency |
| --- | --- | ---: |
| All lengths | $\mathtt{abaabbab}$ | 144 |
| Length at most seven | $\mathtt{ababab}$ | 136 |

Here is a finite calculation reproducing the comparison and the uniqueness of the unrestricted maximum. Start with the empty word of weight one. For each successive input letter $x$, replace each current word $u$ of weight $a$ by $u$ and $ux$, each of weight $a$, adding weights for identical outputs. By induction the two contributions count precisely the choices skipping or using the latest position. After fourteen steps scan the weights, retaining the largest over words of length at most seven and all words of largest overall weight. The latter list consists solely of $\mathtt{abaabbab}$. Its length is eight, again exceeding the cutoff.

**Formal verification.** Lean proves the product rule and the family with a unique maximizer. It separately checks the binary optimum, uniqueness and the exact short maximum. AI researchers assisted with the examples and formal proof.

## Reference

W. Fang, [Maximal number of subword occurrences in a word](https://doi.org/10.56994/JXM.001.002.002), *Journal of Experimental Mathematics* **1** (2025), 218–238, Conjecture 5.7, p. 236.
