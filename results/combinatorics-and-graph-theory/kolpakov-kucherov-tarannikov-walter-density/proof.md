#### Original question.

Write $U=abwbcxcaybazac$; a word avoids $U$ if none of its factors is a nonerasing morphic image of $U$. Pattern variables are distinct from the four letters of the target alphabet. Baker, McNulty and Taylor proved that $U$ is avoidable on four letters but not on three (Baker, McNulty, and Taylor 1989, Theorem 1.1). In (Kolpakov, Kucherov, and Tarannikov 1999, sec. 5, author manuscript p. 12), Kolpakov, Kucherov and Tarannikov ask: *What is the minimal proportion of the 4th letter needed to avoid that pattern?* Néraud lists it under WORDS 1997 as Question 1.1.97.3 (Néraud 2018, sec. 1.1). We answer this separate question, not the general minimum-density problem for arbitrary patterns.



**Theorem 1**. *There is an absolute constant $C$ such that every $U$-free word $W$ of length $n$ on four letters satisfies $$\max_a \left|\#_a(W)-\frac n4\right|\le C\log(n+1).$$ Consequently all four letter frequencies in every infinite $U$-free word are $1/4$, uniformly over its factors of a given length. The logarithmic order cannot be replaced by a smaller uniform order.*





*Proof.* We use a finite structural lemma from Baker–McNulty–Taylor (Baker, McNulty, and Taylor 1989, Corollary 8.5 and Lemma 8.7): for some fixed integer $B$, after trimming $B$ letters from both ends of any sufficiently long $U$-free word, successive letters alternate between the two sides of a two-plus-two bipartition of its alphabet. Increase $B$ to cover the length threshold. Their Lemma 8.9 groups an even middle block into pairs, using the morphism $$h(0)=01,\qquad h(1)=21,\qquad h(2)=03,\qquad h(3)=23,$$ after naming the first side $\{0,2\}$ and the second $\{1,3\}$. The preimage is $U$-free, since a nonerasing occurrence in it would map to an occurrence in the block.

*Finite middle structure.* Put $B_4=3B+4$. No factor $abab$ with $a,b$ single letters is wholly inside the $B_4$-trimmed middle of a $U$-free word. Indeed, after the $B$-trim, choose the pair phase that aligns the four letters as two equal pairs, discarding at most one letter at each end. The inverse block has two equal adjacent letters with at least $B$ letters available on either side, impossible by the trimming lemma in the inverse word.

For a long $W$, write a $B$-trimmed even middle as $h(Z)$, discarding at most one extra letter. Let $V$ be the $B_4$-trimmed middle of $Z$. Both $V$ and $h(V)$ have no length-four square: $h(V)$ is well inside the $B_4$-trimmed middle of $W$. Also $V$ alternates between the sides of some two-plus-two bipartition. Identify a letter of $V$ with the two bits specifying its two output letters in its $h$-block. If the bipartition is determined by either bit, the corresponding parity of $h(V)$ alternates between two letters. Otherwise the bipartition is diagonal (determined by the exclusive-or of the bits); each step then flips exactly one of the two bits. A first-bit flip followed by a second-bit flip gives an unaligned length-four square in $h(V)$: the second bit before the first flip equals the second bit just after it, and the first bit after the first flip equals the first bit after the second. Thus the flips have the form $Y^aX^b$, where $X$ and $Y$ denote flips of the first and second bits. Three successive flips of the same bit give a length-four square in $V$. Therefore $a,b\le2$, contradicting $|V|\ge6$. We have shown that, up to uniformly bounded fringes, one parity alternates internally as well as the two sides alternating.

*Discrepancy recurrence.* Let $D(Z)=\max_a|\#_a(Z)-|Z|/4|$. In the preceding middle structure, each side has half the letters up to an error of at most one, and the two letters on the internally alternating parity each have one quarter up to an error of at most one. Restoring the fringes only changes these bounds by a constant. For every two-letter set $S$, $$|\#_S(Z)-|Z|/2|\le D(Z)+C_0:$$ if $S$ is a side its discrepancy is bounded; otherwise one letter comes from each side, and one of them has bounded discrepancy. Take $C_0$ large enough for short words. In a block $h(Z)$, each output letter occurs once in the image of exactly two input symbols, so its discrepancy from $|h(Z)|/4$ is bounded by $D(Z)+C_0$. Hence for the original $W$, $D(W)\le D(Z)+C_1$ with $|Z|\le |W|/2$. Iteration proves the upper bound. Existence of an infinite avoider follows from (Baker, McNulty, and Taylor 1989, Corollary 5.5 and §8).

*Sharpness.* In the fixed point $H=h^\omega(0)$ of (Baker, McNulty, and Taylor 1989, sec. 3), zeros occur exactly at indices divisible by $4$, starting at index zero: the first symbol of $h(x)$ is zero just when $x\in\{0,2\}$, and these are exactly the letters at even indices in $H$. Let $e(m)=\lceil m/4\rceil-m/4$, and let $d(n)$ be the discrepancy of $1$ in the length-$n$ prefix. As $1$ occurs in $h(0)$ and $h(1)$ and never first in a pair, $$d(2m+\varepsilon)=d(m)+e(m)-\varepsilon/4\qquad(\varepsilon=0,1).$$ For $n_j=2(4^j-1)/3=4n_{j-1}+2$ and $j\ge1$, two iterations give $d(n_j)-d(n_{j-1})=1/2+e(n_{j-1})$, equal to $1/2$ at $j=1$ and to $1$ thereafter. Thus $d(n_j)=j-1/2$. ◻



#### Related work.

The original desubstitution, the fixed point, and the internal alternation for bi-infinite words (Lemma 9.1) are due to Baker, McNulty and Taylor. The finite boundary argument, the uniform discrepancy bound, and the matching-order prefix calculation are the contributions here. The growth exponent of the finite avoiding language and circular avoidance are separate questions.

# AI Usage

OpenAI Dot located and checked the original question and the structural source, developed the finite discrepancy argument, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the 1989 structural hypotheses, both pairing phases and the finite trimming, the diagonal-bit obstruction, and the exact prefix recurrence.





Baker, Kirby A., George F. McNulty, and Walter Taylor. 1989. “Growth Problems for Avoidable Words.” *Theoretical Computer Science* 69 (3): 319–45. <https://doi.org/10.1016/0304-3975(89)90071-6>.





Kolpakov, Roman, Gregory Kucherov, and Yuri Tarannikov. 1999. “On Repetition-Free Binary Words of Minimal Density.” *Theoretical Computer Science* 218 (1): 161–75. <https://doi.org/10.1016/S0304-3975(98)00257-6>.





Néraud, Jean. 2018. “Conferences WORDS, Years 1997–2017: Open Problems and Conjectures.” *Bulletin of the European Association for Theoretical Computer Science*. <https://eatcs.org/beatcs/index.php/beatcs/article/view/540>.




