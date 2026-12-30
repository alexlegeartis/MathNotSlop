# A seven-letter square-freeness test for Thue's third class of words (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For every infinite ternary square-free word omitting both aba and bab, a non-erasing morphism has a square-free image if and only if it is square-free on all factors of the word of length at most seven. This gives a uniform affirmative answer to Currie's 2019 Problem 2. A shortest-square alignment forces an overlap associated with a missing triple; although long obstructions of that form can occur, the same overlap produces a square on a forced five-letter factor. No optimality of the test length is asserted.

## Original question

A square is a word of the form $XX$ for a nonempty word $X$; a square-free word has no square as a contiguous factor. These notions originate in Thue's work [9]. Let $\Sigma=\{a,b,c\}$ and $S_3=\{aba,bab\}$. In his 2019 preprint [1, p. 2, Problem 2], Currie asked whether there is a uniform finite test length for square-freeness of the image of an infinite ternary square-free word $W$ omitting the two triples in $S_3$ under arbitrary non-erasing morphisms. The journal revision [2, p. 2] poses the same question without separate numbering. It concerns factors of one given infinite word, not preservation of all square-free words under a morphism, for which Crochemore's five-letter characterization [3, Corollary 5, p. 224] applies.

Currie's preprint Theorem 1 establishes a length-7 test for the other two classes $S_1,S_2$; the journal version gives length 8 for those classes. Remark 4 of the preprint and Lemma 16 of the journal article exhibit long factors of the form $azbza$ avoiding $S_3$, obstructing a proof that tries to exclude all such factors. The approach below uses Currie's alignment argument but transfers its endpoint overlap to a forced short factor. It answers Problem 2 only.

## 1. The theorem

Let $w$ be any one-sided infinite square-free word over $\Sigma=\{a,b,c\}$ with neither $aba$ nor $bab$ as a factor. For every non-erasing morphism $f:\Sigma^*\to T^*$ into any alphabet $T$,
$
 f(w)\text{ is square-free}
 \quad\Longleftrightarrow\quad
 f(v)\text{ is square-free for every factor }v\text{ of }w,\ |v|\le7.
$
The bound does not depend on the infinite word, the target alphabet or the lengths of its three letter images.

We prove the reverse implication; the forward direction follows since the image of every finite factor is a factor of the image of the infinite word.

## 2. Forced local factors

A ternary square-free word of length at least 30 cannot avoid three distinct square-free length-3 words: Badkobeh, Harju, Ochem and Rosenfeld [4, Example 1, arXiv p. 2]. Their maximum length with three avoided triples is 29.

Consequently every infinite word satisfying the conditions of our theorem contains all ten square-free triples other than $aba,bab$, and the same is true of every infinite tail. In particular every ordered pair of distinct letters occurs. The factors $cbc$ and $cac$ occur at a position strictly after the beginning, because one may apply the assertion to an infinite tail. An occurrence of $cbc$ has preceding and following letters both $a$: a preceding $c$ gives $cc$, a preceding $b$ gives $bcbc$, a following $c$ gives $cc$, and a following $b$ gives $cbcb$, all squares. Therefore $acbca$ is a factor. Likewise $bcacb$ is a factor. These are precisely words $a c b c a$ and $b c a c b$, realizing the omitted triples $aba,bab$ with the repeated intervening letter $c$.

An independent finite verification of the only forced-factor fact used here is quite small. For a fixed third forbidden square-free triple $u\ne aba,bab$, let $L_0=\{\epsilon\}$; let $L_{j+1}$ consist of all $vx$ with $v\in L_j,x\in\Sigma$ whose final three letters are not in $\{aba,bab,u\}$ and whose final $2r$ letters are not two copies of the same word for any $1\le r\le\lfloor(j+1)/2\rfloor$. For lengths less than 3 interpret the first test as no triple. Induction proves that this lists exactly the finite words avoiding all three triples and every square, since a newly created violation must end at the new final letter. With this simple recurrence enumeration gives the first empty level as follows:
$
\begin{array}{c|c}
u & \text{first empty level}\\\hline
abc,\ acb,\ bac,\ bca,\ cab,\ cba & 15\\
aca,\ bcb & 22\\
cac,\ cbc & 24
\end{array}
$
The recurrence thus confirms the required local-factor assertion directly; the stronger general result is already available in [4].

## 3. Local image restrictions and a suffix lemma

Now suppose $f(v)$ is square-free on factors of $w$ of length at most 7. Write $F_x=f(x)$ for $x\in\Sigma$; each $F_x$ is nonempty.

**Fact A (bifix and matching boundaries).** If a nonempty word is simultaneously a suffix of $F_x$ and a prefix of $F_y$, then $x=y$. Indeed, otherwise $xy$ occurs and its image contains two consecutive copies of that word. It follows that if one of $F_x,F_y$ is a prefix or a suffix of the other, then $x=y$: for a prefix relation the entire shorter letter image is the desired suffix of itself, and for a suffix relation it is the corresponding prefix of itself. In particular $F_x=F_y$ implies $x=y$.

**Fact B (fit inside one letter).** If $V$ is a factor of $w$ and $f(V)$ is a factor of a single $F_x$, then $|V|\le3$. If $V$ includes $x$, non-erasing implies $|V|=1$; otherwise $V$ is square-free on the other two letters, and every binary word of length at least four contains a square (either adjacent equal letters or alternation of period two).

**Fact C (suffix and reversed prefix restrictions).** Suppose $\alpha v_1\cdots v_m\beta$ is a factor of $w$, $m\ge3$, and $S$ is a possibly empty suffix of $F_\alpha$, $P$ a nonempty prefix of $F_\beta$. Then $S F_{v_1}\cdots F_{v_m}P$ cannot be a suffix of any $F_\gamma$.

To prove this, if such a suffix exists then $P$ is also a suffix of $F_\gamma$; Fact A forces $\gamma=\beta$. The adjacent $v_m\beta$ is square-free and hence $v_m\ne\gamma$. For any letter $x$ immediately before $v_m\beta$, the nonempty suffix $F_{v_m}P$ of $F_\gamma$ equals a prefix of $f(v_m\beta)$. If $x=\gamma$, the image of $x v_m\beta$, a length-3 factor of $w$, contains a square. Thus $v_{m-1}\ne\gamma$. Repeating with suffixes $F_{v_{m-1}}F_{v_m}P$ and $F_{v_{m-2}}F_{v_{m-1}}F_{v_m}P$, the same reasoning with length-4 and length-5 factors forces $v_{m-2}\ne\gamma$ and the immediately preceding letter $\delta\ne\gamma$, where $\delta=v_{m-3}$ if $m\ge4$, and $\delta=\alpha$ if $m=3$. The consecutive four-letter factor $\delta v_{m-2}v_{m-1}v_m$ would then use only two letters, impossible.

The reversed version also holds: with the same factor of $w$, a nonempty suffix $S$ of $F_\alpha$ and possibly empty prefix $P$ of $F_\beta$, the word $S F_{v_1}\cdots F_{v_m}P$ cannot be a prefix of any $F_\gamma$. To see this, reverse the finite factors and the letter images; all adjacent distinct pairs still occur in the reversed finite-factor language, tested images stay square-free on reversal, and the proved suffix argument applies verbatim. No assumption of existence of a two-sided word is needed.

These facts are the underlying Currie v1 Lemmas 1–4 [1] (journal Lemmas 2–5 [2]); their proofs need no assumption on omitted triples beyond occurrence of every distinct-letter pair. They are reproduced to make the S3 extension fully rigorous.

## 4. Alignment of a shortest image square

Suppose $f(w)$ nonetheless contains a square $XX$, and choose one for which $\ell=|X|\ge1$ is minimal among all nonempty square half-lengths in $f(w)$. Enumerate letters $w=w_0w_1\cdots$ and set $A_r=F_{w_r}$. Locate the start, midpoint, and end cuts of this square in letter images $A_i,A_j,A_k$, respectively. A cut at a boundary is assigned to the image beginning there. For each cut write $A_r=P_rS_r$ with $P_r$ the proper prefix before that cut and $S_r\ne\epsilon$ the remaining suffix. Only the cut suffixes/prefixes corresponding to $i,j,k$ are used. Since $f(w_i\cdots w_k)$ contains the square, $k-i\ge7$, otherwise it would be a tested factor. If $i=j$, one half lies inside $A_i$, and the other contains $A_{i+1}\cdots A_{k-1}$, which would also be a factor of that same single letter image, contrary to Fact B and $k-i-1\ge6$. The case $j=k$ is identical with the halves interchanged. Hence $i<j<k$, and
$
 X=S_i U P_j=S_j V P_k,\qquad
 U=A_{i+1}\cdots A_{j-1},\quad V=A_{j+1}\cdots A_{k-1}.
 \tag{1}
$
The numbers of interior letters $j-i-1$ and $k-j-1$ sum to $k-i-2\ge5$; at least one is at least 3.

**Length inequalities.** We first prove
$
 |S_j|+|P_j|\le\ell,\qquad |S_i|+|P_k|\le\ell. \tag{2}
$
If the first fails, equation (1) gives $|S_j|>|S_iU|$ and $|P_j|>|VP_k|$. Because $S_j$ is the prefix of $X$ of that length, it is $S_i U P$ for a nonempty prefix $P$ of $A_j$, which is a forbidden suffix of $A_j$ by Fact C if its interior input block has at least three letters. Similarly $P_j$, a suffix of $X$ of the stated length, is $S V P_k$ for some nonempty suffix $S$ of $A_j$, a forbidden prefix by reversed Fact C if its interior input block has at least three letters. One of these two blocks has at least three, giving a contradiction. If the second inequality fails, then $|S_i|>|S_jV|$ and $|P_k|>|UP_j|$. Using equation (1) as before, $S_i=S_jV P$ for a nonempty prefix $P$ of $A_k$, and $P_k=S U P_j$ for a nonempty suffix $S$ of $A_i$. Apply Fact C or its reversed form according to which interior block has at least three letters. This proves both inequalities. Empty endpoint prefixes are allowed in the reversed assertion. This recovers Currie v1 Lemma 5 [1].

**Equality of endpoint prefixes.** Suppose $|P_j|>|P_k|$. By the first inequality in (2), $|P_j|\le |VP_k|$. In the second copy of $X$, the portion matching $P_j$ (the ending prefix of the first copy) therefore begins in a full letter image $A_m$ with $j+1\le m\le k-1$. There is a nonempty suffix $Q$ of $A_m$ such that
$
 P_j=Q A_{m+1}\cdots A_{k-1}P_k.
$
Since $Q$ is a prefix of $A_j$, Fact A gives $w_m=w_j$ and $A_m=A_j$. As $P_j$ is a proper prefix of $A_j$, $Q$ is a proper suffix of $A_m$, so $d=|A_j|-|Q|$ is positive. The full copy of $A_m$ lies inside the second half of the square and thus has length at most $\ell$. By equality of the two copies of $X$, translation of this full image by $-\ell$ gives an occurrence of the very same word $A_j$ in the first half, ending $ |Q| $ letters after the actual start of $A_j$. Its start precedes that of the actual $A_j$ by exactly $d$, so the two occurrences overlap and $0<d<|A_j|\le\ell$. Two occurrences of the same word of length $r$ with starting positions separated by $d<r$ give a word of length $r+d$ with period $d$: for positions $0\le t<r$, the letters at $t,t+d$ agree. In particular its first $2d$ letters form a square of half-length $d$, contradicting minimality of $\ell$.

If $|P_k|>|P_j|$, the second inequality in (2) ensures $|P_k|\le|UP_j|$. The matching suffix of the first copy begins in a full image $A_m$, $i+1\le m\le j-1$; its nonempty suffix $Q$ is a prefix of $A_k$, so $A_m=A_k$. Translate $A_m$ by $+\ell$ into the second half, where it overlaps the actual $A_k$ by $Q$. The same period argument gives a shorter square, since again this full $A_m$ lies within a half of length $\ell$. Both cases are impossible, hence $|P_j|=|P_k|$, and since they are suffixes of $X$, $P_j=P_k$. This is an alternative short-overlap proof of the strict-prefix case of Currie's v1 Lemma 6 [1, pp. 4–5], where the same case is treated using nearby repeated letters.

**Alignment of whole letter images.** Cancel the common prefix pieces $P_j=P_k$ from the right in (1). Compare the two remaining strings from their ends. Whenever both have a last complete letter image, the shorter image is a suffix of the longer (as both strings are equal); Fact A forces equality of the corresponding symbols and images. Cancel them. If one list of complete images is exhausted before the other, the remaining nonempty suffix $S_i$ or $S_j$ would end in a complete letter image. Fact A forces that last complete image to equal the entire letter image of which this is a suffix, impossible because a nonempty other cut suffix precedes that complete image on the other side. Thus the lists exhaust simultaneously, so
$
 j-i=k-j,\quad S_i=S_j,\quad
 w_{i+1}\cdots w_{j-1}=w_{j+1}\cdots w_{k-1}=z .
 \tag{3}
$
The length of $z$ is at least three, because the summed number of interior letters was at least five and the two counts are equal.

Set $\alpha=w_i,\beta=w_j,\gamma=w_k$, $S=S_i=S_j\ne\epsilon$, $P=P_j=P_k$. Then $w$ contains $\alpha z\beta z\gamma$ with $\alpha,\gamma\ne\beta$: equality of either neighbor endpoint with $\beta$ would give a square of adjacent blocks in $w$. Also
$
 F_\beta=PS,\quad F_\alpha\text{ ends with }S,\quad
 F_\gamma\text{ starts with }P .
 \tag{4}
$
The word $F_\alpha F_\beta F_\gamma$ therefore contains the square $(SP)(SP)$ (nonempty because $S\ne\epsilon$). Hence $\alpha\beta\gamma$ is not a factor of $w$, otherwise the tested factor of length 3 would have nonsquare-free image. The alignment and this obstruction recover the content of Currie v1 Theorem 2 [1] (journal Corollary 11 [2]), with the explicit endpoint relationship (4) retained for transfer.

## 5. The S3 short-witness transfer

By Section 2, the missing square-free triple $\alpha\beta\gamma$ must be $aba$ or $bab$, so $\gamma=\alpha$ and the third letter is $c$. In the first case $acbca$ is forced; in the second case $bcacb$ is forced.

In either case the factor $\alpha c\beta c\alpha$ occurs in $w$, and by (4) its image $F_\alpha F_c F_\beta F_c F_\alpha$ contains the square
$
 \bigl(S F_c P\bigr)\bigl(S F_c P\bigr),
$
since $F_\beta=P S$. The repeated word is nonempty (in particular $F_c\ne\epsilon$). This is impossible by the square-free image assumption on factors of length at most 7, because this factor has length 5.

The contradiction proves the theorem, with a single uniform constant $7$ for every $w$ omitting $S_3$. Note the logical difference from the earlier proof route: one need not rule out long factors $\alpha z\beta z\alpha$. Those long factors may truly occur, as the original examples show; their role in producing an output square is already captured by the same endpoint split on a forced short factor. The argument establishes sufficiency of 7, not its optimality.

## Related work and scope

The alignment lemmas and missing-triple conclusion are due to Currie [1, Lemmas 1–6 and Theorem 2; 2, Lemmas 2–5 and Corollary 11]. The occurrence of all but the two omitted square-free triples follows from Badkobeh, Harju, Ochem and Rosenfeld [4, Example 1]; their later Theorem 10 and Corollary 11 concern the Hall–Thue language omitting $010,212$, not the present language omitting $010,101$ under relabelling. The short extension of a palindrome in a square-free ternary word is also used in Ochem [5, Lemma 3.2, p. 154]. Badkobeh and Ochem [6, Theorem 2] characterize the recurrent language of the $S_3$ class via a specific morphic word; their subsequent work [7] and the formula-avoidance characterization of Ochem and Rosenfeld [8, Theorem 15] concern related morphic-word characterizations. These results are distinct from a uniform finite test for an arbitrary non-erasing morphism applied to a given $S_3$-avoiding infinite word. The contribution here is the short-witness transfer using the endpoint split, not the earlier alignment or forced-factor results.

## References

1. J. D. Currie, [Finite test sets for morphisms which are square-free on some of Thue's square-free ternary words](https://arxiv.org/abs/1902.05651v1), arXiv:1902.05651v1 (2019), [Problem 2, p. 2](https://arxiv.org/pdf/1902.05651v1#page=2).
2. J. D. Currie, [Finite Test Sets for Morphisms That Are Squarefree on Some of Thue's Squarefree Ternary Words](https://cs.uwaterloo.ca/journals/JIS/VOL22/Currie/currie20.html), *Journal of Integer Sequences* **22** (2019), Article 19.8.2; [full text](https://cs.uwaterloo.ca/journals/JIS/VOL22/Currie/currie20.pdf).
3. M. Crochemore, [Sharp characterizations of squarefree morphisms](https://doi.org/10.1016/0304-3975(82)90023-8), *Theoretical Computer Science* **18** (1982), 221–226.
4. G. Badkobeh, T. Harju, P. Ochem and M. Rosenfeld, [Avoiding square-free words on free groups](https://doi.org/10.1016/j.tcs.2022.04.025), *Theoretical Computer Science* **922** (2022), 206–217; [arXiv:2104.06837v3](https://arxiv.org/abs/2104.06837v3).
5. P. Ochem, [Binary words avoiding the pattern AABBCABBA](https://doi.org/10.1051/ita/2010010), *RAIRO – Theoretical Informatics and Applications* **44** (2010), 151–158.
6. G. Badkobeh and P. Ochem, [Characterization of some binary words with few squares](https://doi.org/10.1016/j.tcs.2015.03.044), *Theoretical Computer Science* **588** (2015), 73–80.
7. G. Badkobeh and P. Ochem, [More characterizations of morphic words](https://doi.org/10.1016/j.tcs.2026.115875), *Theoretical Computer Science* **1072** (2026), 115875; [arXiv:2312.10757](https://arxiv.org/abs/2312.10757).
8. P. Ochem and M. Rosenfeld, [Avoidability of Palindrome Patterns](https://doi.org/10.37236/9593), *Electronic Journal of Combinatorics* **28** (2021), P1.4; [arXiv:2005.05505](https://arxiv.org/abs/2005.05505).
9. J. Berstel, [Axel Thue's papers on repetitions in words: a translation](https://oeis.org/A010060/a010060.pdf), Publications du LaCIM, vol. 20, Université du Québec à Montréal, 1995.

## AI Usage

OpenAI Dot developed the short-witness transfer and the exposition of the proof.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the complete alignment and transfer arguments, and related literature.
