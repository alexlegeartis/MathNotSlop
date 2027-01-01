# Nonsingularity of the overlap matrix for gapped patterns (2008)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 30 December 2026; revised 1 January 2027.

## Abstract

We prove that the reduced overlap matrix introduced by Pozdnyakov (2008) for the waiting time of a two-box gapped pattern in an i.i.d. sequence is nonsingular. This proves his solvability conjecture in Remark 4.1 and gives uniqueness. A finite-state maximum principle forces the normalized signed capital of a kernel vector to vanish on every history up to first occurrence; isolating the first entrant then gives a triangular system. The argument applies to the discounted matrix and to the refined suffix marking without the original subword restriction.

Pozdnyakov introduced a reduced linear system for the first occurrence of a two-box pattern. He asked in Remark 4.1:

> It seems safe to conjecture that a solution always exists.
[Pozdnyakov (2008), Remark 4.1, p. 6 of his manuscript](https://vladimir-pozdnyakov.github.io/papers/gap1.pdf#page=6).

Here a solution refers to system (1) of his paper [4, pp. 5–6 of the author’s manuscript]. Let $Z_1,Z_2,\ldots$ be independent identically distributed letters from a finite alphabet $\Omega$, with $\pi(a)>0$ for every letter and $\sum_a\pi(a)=1$. Let $P,S$ be nonempty words of lengths $p,s$, and let $0\le d_1\le d_2$ be integers. A motif is a word $PgS$ with arbitrary gap word $g$ of length between $d_1$ and $d_2$. Equivalently a word of length $n$ between $p+s+d_1$ and $p+s+d_2$ is a motif if $P$ occurs at its beginning and $S$ at its end. Let $\tau$ be the first time a motif is completed.

Call a finite word *live* if it contains no motif, and *admissible* if it contains no motif ending strictly before its last position. Thus an admissible word is either live or a history at the first completion (the empty word is live). These are the only histories considered below. Write $\widehat C$ for admissible words that themselves are motifs. Any suffix of an admissible word is admissible. Appending a single letter to a live word also gives an admissible word, even if a motif first completes across the append boundary.

The source first assumes that $S$ is not a subword of $P$. The template of $v\in\widehat C$ records the letters of all complete occurrences of $P$ and of the terminal $S$, with stars at every other position. In the refinement proposed in [4, §7], it also records the longest suffix of $v$ that is a prefix of $P$ (all matching suffixes may equivalently be recorded, because they are nested). Let $T_1,\ldots,T_N$ be the distinct resulting templates. The template length and the locations of all complete $P$ copies determine the equivalence classes of [4, §4], with the additional suffix-prefix match in §7. Indeed, each specified coordinate is determined by one of those copies, the terminal $S$, or the additional suffix. Conversely, all those copies and the additional recorded suffix can be read from the template: a full copy in the underlying word is recorded, and any copy seen in recorded letters necessarily occurs in that word. The longest recorded suffix-prefix determines all shorter matching suffix-prefixes by its actual letters. Thus equality of templates exactly means equality of the source scenario classes. Since all motif lengths are bounded by $L=p+d_2+s$, there are finitely many templates.

For templates $E,T$ of lengths $m,n$ define
\[
 \delta(u,v)=\begin{cases}1,&v=*,\\ \pi(v)^{-1},&u=v\in\Omega,\\ 0,&\text{otherwise},\end{cases}
 \qquad
 W(E,T;\alpha)=\sum_{\ell=1}^{\min(m,n)}\alpha^{1-\ell}
   \prod_{j=1}^{\ell}\delta(E_{m-\ell+j},T_j).
\]
Set $W(\alpha)_{ij}=W(T_i,T_j;\alpha)$. At discount $\alpha=1$ this is Remark 4.2; for $0<\alpha\le1$ it is also the discounted overlap in §6 (system (3)). A star is a pause, not a demanded special observation. In the original question $W(1)y=\mathbf1$.

**Theorem 1.**
 For every choice of finite alphabet, strictly positive letter masses, nonempty words and finite gap interval above, $W(\alpha)$ is nonsingular for $0<\alpha\le1$, using the original templates when $S$ is not a subword of $P$, and the refined templates without this restriction. In particular the original system $W(1)y=\mathbf1$ has a unique real solution.


**Proof.**
 For a team template $T$, define the payoff $b(u,T)$ of observing a word or marked word $u$ from the beginning of that team's bets. If $|u|>|T|$, set $b(u,T)=0$. Otherwise it is the product of the $\delta$ factors at the first $|u|$ coordinates, with the empty product equal to one. Thus $b(u,T)>0$ exactly when the observed word matches all the specified letters of the observed team prefix. When it matches, the value depends only on the team and the observed length, not on the letters at the pauses. In particular, if an ordinary word matches an entire template, its specified initial $P$ and terminal $S$ and its length make it a motif.

Let $u_\ell(w)$ be the suffix of length $\ell$ of $w$. Define the normalized signed capital of a history $w$ by
\[
 C_y(w)=\sum_j y_j\sum_{\ell=1}^{|w|}\alpha^{1-\ell}b(u_\ell(w),T_j),
 \qquad D=\sum_j y_j.\tag{1}
\]
In the usual betting interpretation, the entrant in round $a$ stakes $y_j\alpha^a$ and follows template $T_j$; (1) is the capital at time $t=|w|$ divided by $\alpha^t$. The algebraic definition permits any real $y_j$ and does not require signed probabilities. Overlong suffixes have payoff zero, so (1) depends only on the last $L$ letters of $w$ (or all of $w$ when shorter). Consequently $C_y$ takes only finitely many values on admissible histories. Also $C_y(\varnothing)=0$.

### Terminal overlap

Take an admissible terminal history $w$, and let $v$ be its longest motif suffix, with template $E$. Such a suffix exists because an admissible history in which a motif has occurred must end at that occurrence. The suffix $v$ belongs to $\widehat C$.

First no entrant before the start of $v$ can have positive payoff. If the elapsed length $\ell$ of such an entrant were larger than $|v|$ but at most its team's length, then
\[
 p+d_1+s\le |v|<\ell\le |T_j|\le L.
\]
Matching the initial $P$ would place a complete $P$ at that entrance; the actual terminal $S$, together with the same length bound, would give a longer motif suffix, contrary to the choice of $v$. An entrant with elapsed length greater than its team's length has payoff zero by definition. Thus it suffices to sum over suffixes of $v$.

Next consider a matched observed team prefix of length $\ell\le |v|$, whose actual observations are the suffix of $v$ of that length. Each specified letter of the team comes from a marked $P$ copy, the terminal $S$, or the added suffix-prefix marking. A wholly observed copy of $P$ is a complete copy in $v$, and hence is recorded in $E$. A partly observed copy contributes a prefix of $P$ ending at the last position of $v$. Under the original assumption, this prefix cannot be longer than $s$; otherwise its terminal $S$ would occur inside $P$. Therefore its letters lie inside the recorded terminal $S$. Under the refined convention this prefix of $P$ is recorded by the suffix-prefix marking. An observed portion of the team's terminal $S$ is within the terminal $S$ of $v$, because the elapsed length is no greater than the team's length. An observed portion of a team's additional suffix-prefix is itself a prefix of $P$ ending at the last position of $v$, and is likewise recorded in the refined template.

It follows that every matched specified letter in the actual observed suffix is retained in the corresponding suffix of $E$. Conversely, any match with the recorded letters is a match with the actual letters. The payoffs are identical, including zero on a mismatch. Summing the discounted contributions gives the exact terminal row
\[
 C_y(w)=\sum_j W(E,T_j;\alpha)y_j.\tag{2}
\]
This is the source overlap formula, without replacing the matrix by that of a different exact-word problem.

### A finite maximum principle

On a live history no team can have completed a nonzero match, because a complete template match is a motif. For each continuing team prefix, averaging the next payoff over one new letter leaves its previous payoff unchanged: a specified letter has expected multiplier $\pi(a)\pi(a)^{-1}=1$, and a pause always has multiplier one. Each old nonzero entrant's normalized discount factor is multiplied by $\alpha^{-1}$. Each new entrant supplies average normalized payoff one. Thus for every live history $w$,
\[
 \sum_{a\in\Omega}\pi(a)C_y(wa)=\alpha^{-1}C_y(w)+D.\tag{3}
\]
Here $wa$ is still admissible, even if this letter completes the first motif. This identity involves only a finite sum; no limiting martingale assertion is needed.

Suppose $W(\alpha)y=0$. By (2), $C_y$ is zero on every terminal admissible history. If $D\ge0$, we claim $C_y\le0$ on every admissible history. Otherwise its finite range has a positive maximum $M$, attained at a live history. The left-hand side of (3) is at most $M$, yet its right-hand side is at least $M$, because $0<\alpha\le1$ and $D\ge0$. Every $\pi(a)>0$; equality therefore forces every successor to have value $M$. A terminal history has value zero, so such successors must all be live. Appending the letters of any fixed motif must eventually produce a first completion, possibly sooner than its final letter. Repeating the equality argument along this finite sequence would force that terminal history to have value $M>0$, impossible. This proves the claim. Evaluating (3) at the empty word now gives $D\le0$, hence $D=0$.

If instead $D\le0$, the same argument applies to $-C_y$ with drift $-D$. It yields $C_y\ge0$ and $D\ge0$, also forcing $D=0$. We can now apply the claim in both signs, concluding
\[
 C_y(w)=0\quad\text{for every admissible history }w.\tag{4}
\]
The finiteness of the capital range, not finiteness of the set of entire histories, is what justifies attainment of the maximum.

### Isolating the first entrant

For a nonempty admissible word $w$, its tail $w'$ obtained by deleting the first letter remains admissible. The contributions to the normalized capital from all entrants after the first have exactly the same suffixes and weights as the capital of $w'$. Subtracting (1) for the two words and using (4) yields
\[
 0=C_y(w)-C_y(w')=\alpha^{1-|w|}\sum_j b(w,T_j)y_j.\tag{5}
\]
The positive discount factor can be cancelled.

If $y\ne0$, let $L_*$ be the largest template length among its nonzero coordinates. Among the templates of length $L_*$ with nonzero weight, choose $T_i$ with the fewest specified positions and choose an admissible motif representative $w_i$ of that template. Apply (5) with $w=w_i$. A shorter team has zero payoff because the observation is overlong (a prior completion in such a history is impossible), and a longer team has zero coefficient by the choice of $L_*$. If an equal-length team $T_j$ matches $w_i$, all its specified coordinates are also specified in $T_i$, with the same letters. Indeed, its complete prescribed $P$ copies and terminal $S$ occur in $w_i$, and its additional suffix-prefix, if used, is recorded there as well. If the two lists of specified positions have the same size, their inclusion and equality of letters imply $T_i=T_j$; if $T_j\ne T_i$, it has strictly fewer specified positions. Such a team's coefficient is zero by the minimal choice of $T_i$. Hence (5) reduces to $b(w_i,T_i)y_i=0$. The diagonal payoff is a product of positive inverse letter probabilities, so $y_i=0$, a contradiction.

The kernel of the square matrix is trivial. Therefore $W(\alpha)$ is invertible, and every right-hand side, including $\mathbf1$ at $\alpha=1$, has a unique real solution. 
□

## Source example and waiting-time formula

In [4, Example 4.3, author's manuscript p. 5], take the alphabet $\{A,B,C\}$ with equal probabilities $1/3$, $P=AA$, $S=AB$, and a gap of length one or two. In the source order the six templates are $AA**AB, AA*AB, AAA*AB, AA*AAB, AAAAB, AAAAAB$. Applying the overlap formula of Remark 4.2 at these probabilities gives
\[
 W(1)=\begin{pmatrix}
81&0&0&0&0&0\\
0&81&0&0&0&0\\
81&81&243&0&0&0\\
90&9&0&252&0&0\\
18&90&27&9&243&0\\
99&90&270&252&243&729
\end{pmatrix}.
\]
In rows 4–6 the author’s manuscript swaps the first two columns relative to Remark 4.2. The determinant of the corrected matrix is $71\,172\,243\,193\,212$, the product of its diagonal entries. The six stakes in this order are $(1/81,1/81,-1/243,-1/1134,-1/1134,1/3402)$; their sum has reciprocal $3402/65$. Since $y_1=y_2$, the interchange changes neither the solution nor the author’s mean formula.

With the unique solution of $W(1)y=\mathbf1$, the waiting-time formula $\mathbb E\tau=(\sum_j y_j)^{-1}$ is precisely Pozdnyakov's established Theorem 4.1. In that theorem the assumption of a solution has now been discharged. For completeness, we recover the established formula by the same finite-history argument without optional stopping.

**Proposition 1.**
At $\alpha=1$, if $W(1)y=\mathbf 1$, then $D=\sum_j y_j>0$ and $\mathbb E\tau=1/D$.


**Proof.**
At $\alpha=1$ the normalized capital $C=C_y$ has terminal value one and live transition average $C+D$. If $D\le0$, the function $1-C$ has terminal value zero, is positive at the empty word, and its average at a live state is at least its current value. The maximum argument above gives a contradiction; hence $D>0$. Applying that argument to $C-1$ now shows $C\le1$. Therefore $H=(1-C)/D$ is nonnegative, vanishes at terminal histories, and satisfies
\[
 H(w)=1+\sum_a\pi(a)H(wa)\quad\text{for live }w.
\]
To identify this with the expected number of further letters till first completion, put $H_0=0$ and let $H_{n+1}$ be zero on terminal histories and $1+\sum_a\pi(a)H_n(wa)$ on live ones. These are exactly the finite-horizon expected remaining waits truncated at $n$, by conditioning on the next independent letter. They increase with $n$ and are bounded above by $H$. Their supremum $F$ is the expected remaining wait, and it satisfies the same equations as $H$ because the sum is finite. Both functions depend only on the suffix state of length at most $L$: the admissible history is live exactly when that suffix is live, and the next suffix state is determined by the current suffix and the new letter. Thus $H-F$ has finite range, is zero on terminal histories, and its next-letter mean equals its current value on live histories. Applying the same maximum principle in both signs gives $H=F$. At the empty word $C=0$, so $\mathbb E\tau=H(\varnothing)=1/D$. The preceding calculation for Example 4.3 gives $3402/65$.
□

The endpoint $\alpha=0$ of the probability generating function is trivial since $\tau\ge1$; it is not included in the overlap matrix definition.

## Related work and scope

Li [2] and Gerber and Li [1] introduced martingale methods for exact patterns. The ordinary nonredundant exact-word overlap matrix, including its discounted counterpart, is treated by Pozdnyakov, Glaz, Kulldorff and Steele [5, §§2.1–2.2], who credit its nonsingularity to Gerber and Li, and Zajkowski [10] also assumes that no competing exact word contains another. Those matrices differ from Pozdnyakov's compressed star-template system, which uses the longest motif suffix and retains nested ending scenarios. The treatment by Pozdnyakov and Steele [6, §1.5.2 of the author's manuscript] uses compressed star templates for variable-length scans with repeated copies of one word, still assuming solvability in equation (1.13) and Theorem 1.5.1. The compressed method itself is therefore prior. The present result proves the conjectured solvability of the particular two-box system of Remark 4.1, with uniqueness and the two extensions just stated.

The calculation of waiting-time distributions for structured motifs predates this result: Stefanov, Robin and Schbath [8] obtained probability generating functions in 2007, under a simplifying restriction, and later treated arbitrarily many boxes [9]. See also Stefanov [7] and Martin, Brooks and Mdziniso [3, §3.1], who discuss earlier unrestricted auxiliary Markov calculations by Nuel and Martin. The result here concerns invertibility of the particular reduced overlap matrix, not a new algorithmic possibility of calculating waiting-time distributions. No general multi-box or Markov-dependent conjecture is asserted.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6888996faec32e0a8afc240b49f1dcfb574c9e64/results/probability-and-statistics/pozdnyakov-gapped-pattern-overlap-invertibility/lean) verifies the exact finite alphabet, positive normalized probabilities, admissible histories and both template conventions. It proves the terminal overlap and nonsingularity for every positive discount at most one, the unique solution for every right-hand side, and the waiting-time identity through finite i.i.d. truncated expectations and their supremum. The exact example is verified for the underlying scenario classes and corrected overlap entries and stakes. No additional mathematical assumptions are used. Twenty-two modules were independently replayed; twenty-two axiom reports use only standard Lean axioms. The probability generating function at positive discount is not separately formalized.

## AI Usage

OpenAI Dot developed the kernel argument, revised finite-state proof and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, numerical example and formal coverage, independently replaying twenty-two modules. This is not human peer review.

## Revision history

This revision replaces the stopped-martingale argument by a finite-range maximum principle and makes the first-entrant reduction and both marking conventions explicit. It adds a check of the source example, noting an interchange in the author's manuscript that leaves the stakes and mean unchanged. The theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a69152a2aef7297460a6634376c524ae6dabd090/results/probability-and-statistics/pozdnyakov-gapped-pattern-overlap-invertibility/note.pdf).

## References

**[1]** Hans U. Gerber and Shuo-Yen Robert Li. The occurrence of sequence patterns in repeated experiments and hitting times in a Markov chain. *Stochastic Processes and their Applications*, 11(1):101–108, 1981. [doi:10.1016/0304-4149(81)90025-9](https://doi.org/10.1016/0304-4149%2881%2990025-9).

**[2]** Shuo-Yen Robert Li. A martingale approach to the study of occurrence of sequence patterns in repeated experiments. *The Annals of Probability*, 8(6):1171–1176, 1980. [doi:10.1214/AOP/1176994578](https://doi.org/10.1214/AOP/1176994578).

**[3]** Donald E. K. Martin, Hunter Brooks and Nonhle Mdziniso. Efficient computation of probability distributions of pattern statistics through auxiliary Markov chains – some considerations. *Methodology and Computing in Applied Probability*, 28:59, 2026. [doi:10.1007/s11009-026-10287-6](https://doi.org/10.1007/s11009-026-10287-6).

**[4]** Vladimir Pozdnyakov. A note on occurrence of gapped patterns in i.i.d. sequences. *Discrete Applied Mathematics*, 156(1):93–102, 2008. [doi:10.1016/j.dam.2007.08.026](https://doi.org/10.1016/j.dam.2007.08.026). [Author manuscript](https://vladimir-pozdnyakov.github.io/papers/gap1.pdf).

**[5]** Vladimir Pozdnyakov, Joseph Glaz, Martin Kulldorff and J. Michael Steele. A martingale approach to scan statistics. *Annals of the Institute of Statistical Mathematics*, 57(1):21–37, 2005. [doi:10.1007/BF02506876](https://doi.org/10.1007/BF02506876).

**[6]** Vladimir Pozdnyakov and J. Michael Steele. Martingale methods for patterns and scan statistics. In Joseph Glaz, Vladimir Pozdnyakov and Sylvan Wallenstein (eds.), *Scan Statistics: Methods and Applications*, pp. 289–317. Birkhäuser Boston, 2009. [doi:10.1007/978-0-8176-4749-0_14](https://doi.org/10.1007/978-0-8176-4749-0_14). [Author manuscript](https://vladimir-pozdnyakov.github.io/papers/naus.pdf).

**[7]** Valeri T. Stefanov. Occurrence of patterns and motifs in random strings. In Joseph Glaz, Vladimir Pozdnyakov and Sylvan Wallenstein (eds.), *Scan Statistics: Methods and Applications*, pp. 351–367. Birkhäuser Boston, 2009. [doi:10.1007/978-0-8176-4749-0_16](https://doi.org/10.1007/978-0-8176-4749-0_16).

**[8]** Valeri T. Stefanov, Stéphane Robin and Sophie Schbath. Waiting times for clumps of patterns and for structured motifs in random sequences. *Discrete Applied Mathematics*, 155(6–7):868–880, 2007. [doi:10.1016/j.dam.2005.07.016](https://doi.org/10.1016/j.dam.2005.07.016).

**[9]** Valeri T. Stefanov, Stéphane Robin and Sophie Schbath. Occurrence of structured motifs in random sequences: Arbitrary number of boxes. *Discrete Applied Mathematics*, 159(8):826–831, 2011. [doi:10.1016/j.dam.2010.12.023](https://doi.org/10.1016/j.dam.2010.12.023).

**[10]** Krzysztof Zajkowski. A note on the gambling team method. *Statistics & Probability Letters*, 85:45–50, 2014. [doi:10.1016/j.spl.2013.11.003](https://doi.org/10.1016/j.spl.2013.11.003); [arXiv:1310.4316v2](https://arxiv.org/abs/1310.4316v2).
