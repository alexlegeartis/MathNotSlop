# A binary pattern avoidable by words but not by long palindromes (2007)

## Question and theorem

A pattern occurs when a non-erasing substitution of nonempty words for its variables is a contiguous factor. A pattern is 2-avoidable if an infinite binary word avoids it. Mikhailova and Volkov (WORDS 2007) asked whether every pattern avoidable over a given alphabet has arbitrarily long palindromic avoiders over the same alphabet, as recorded by Jean Néraud, [Question 1.1.07.1](https://arxiv.org/pdf/1705.04055v1#page=6) (2017), and repeated in the 2018 update.

**Theorem.** The pattern $P=ABABCBABA=(AB)^2C(BA)^2$ is binary avoidable, but every binary palindrome of length at least 69 contains it.

## Proof

[Fraenkel and Simpson (1995)](https://doi.org/10.37236/1196) construct an infinite binary word whose only distinct squares are 00, 11 and 0101. An occurrence of P with images U,V of A,B would contain both $(UV)^2$ and $(VU)^2$, each of length at least 4. The first would have to be 0101, forcing U=0, V=1, so the second would be the absent square 1010. Thus the infinite word avoids P.

**Lemma.** Every binary word of length at least 34 contains a square $(UV)^2$ with both U,V nonempty constant-letter words.

Suppose otherwise. Its maximal constant-letter runs have lengths $r_1,\ldots,r_s\in\{1,2,3\}$ (a run of four equal letters would contain a forbidden square). For $s\ge3$ set $\Delta_j=r_{j+2}-r_j$, $1\le j\le s-2$. If $\Delta_j\le0$ and $\Delta_{j+1}\ge0$, four consecutive runs of alternating letters a,b contain $(a^{r_{j+2}}b^{r_{j+1}})^2$: take the suffix of the first run, both middle runs, then the prefix of the fourth. Therefore $\Delta_j\le0$ implies $\Delta_{j+1}<0$. The differences consist of a positive prefix (at most four terms: at most two increases in each parity), at most one zero, and a negative suffix (at most four terms by the same reasoning). Hence $s\le11$ and the word length is at most 33. The cases $s\le2$ are immediate. This proves the lemma.

Now let w be a binary palindrome of length $N\ge69$. The first 34 letters contain $(UV)^2$ as above, ending at an index $t\le34$. Both U and V are palindromes, so the reflected factor is $(VU)^2$, starting at $N+1-t$. These factors are separated by a nonempty gap G of length $N-2t\ge1$. Hence w contains $(UV)^2G(VU)^2$, an occurrence of P. The upper bound 69 is not claimed to be optimal.

## Related Work

[Ochem–Rosenfeld (2017)](https://doi.org/10.37236/6536), pp.3,10, already establish ordinary binary avoidability of the associated formula ABAB.BABA (replace isolated C by a dot). The palindromic obstruction is the contribution. [Shallit (2016)](https://arxiv.org/abs/1612.05320v1) concerns critical exponents of palindromes, not this arbitrary-pattern question. The original conference proceedings and full 2009 article were inaccessible; the exact statement is directly verified in the 2017 and 2018 conference-question records.
