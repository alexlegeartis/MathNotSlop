# Original question

Here $x^R$ is the reversal of a nonempty binary word $x$. If a factor has length $\ell$ and an integer period $p\ge1$, its repetition exponent for that period is $\ell/p$. Du, Mousavi, Rowland, Schaeffer and Shallit ask:

> How many binary words of length $n$ avoid both the pattern $xxx^R$ and $(2+\alpha)$-powers? *Open Problem 13, §4.1 of (Du et al. 2017), author manuscript p. 15.*

Their $\alpha$ is $\varphi$; equality with the threshold is impossible for a finite factor. The same joint question first appeared in 2014 as the last clause of Open Problem 46, p. 40 of (Du et al. 2014); it is renumbered Open Problem 49 in versions 2–4.



**Theorem 1**. *The number of joint avoiders of length $n$ is at most $C(n+1)^K$ for absolute constants $C,K$. The exact count is computable by an explicit algorithm in time polynomial in $n$.*



# Block substitutions

Use the two block symbols in $\mathcal A=\{S,L\}$ and $\Phi(S)=SL,\ \Phi(L)=SLL$. Put $c=SLSL$. The two words $\Phi^3(a)$ start with $c$, so define $\theta(a)=c^{-1}\Phi^3(a)c$ for $a=S,L$, with $c^{-1}$ denoting prefix deletion. Their lengths are $13$ and $21$, both odd, and both end in $c$. Hence $$\Phi^3(z)c=c\theta(z)
  \qquad (z\in\mathcal A^*).$$ For a pair of binary blocks, encode a block word by concatenating the corresponding blocks and complementing alternately. Write $H_i^\eta(y)$ for this encoding at level $i$ and initial phase $\eta\in\{0,1\}$, with initial blocks $00100$ and $00100100$. Define each next pair by applying $H_i^0$ to $\theta(S)$ and $\theta(L)$. Odd lengths give the exact phase identity $$H_{i+1}^\eta(y)=H_i^\eta(\theta(y)).$$

We use two established facts about this coding. A pair is suitable if its blocks can be written $\ell m$ and $\ell\ell^R$ for nonempty binary words $\ell,m,q$, where $\ell m=m^R\ell^R$ and $\ell\ell^R=\ell m m^R q$. The initial pair is suitable with $(\ell,m,q)=(0010,0,00)$. Suitability is preserved by the stated lift (Currie and Rampersad 2016, Lemma 10); Hughes gives the same lift with the phases explicit in (Hughes 2026a, Step 4). Also, for either phase and any suitable pair, a coded word avoiding $xxx^R$ cannot contain any of the 37 forbidden block factors in the list of Currie and Rampersad. We use the symbolic certificates of (Hughes 2026a, Lemma 6), also documented in (Hughes 2026b). For clarity, the particular families used below are $$\begin{array}{ll}
 F_1=\mathcal A SSSL\,D, &F_2=LSSL\,D,\\
 F_4=\mathcal A LSLLL\,\mathcal A,&F_5=\Phi(\mathcal A SS\,\mathcal A),\\
 F_6=\Phi(\mathcal A LLLSL\,D),&F_7=\Phi^2(LLL\,\mathcal A),\\
 F_8=\Phi^2(\mathcal A LSS\,\mathcal A),&D=\{L,SS,SL\}.
\end{array}$$ Products of sets here mean all concatenations.

# Desubstitution with bounded ends

Suppose $H_i^\eta(y)$ is a joint avoider, and write $u_0=y$. At each stage $j=0,1,2$ we will have $\Phi^j(u_j)$ as a factor of $y$. No constant run in $u_j$ then has eight letters. Indeed, a run $a^8$ gives eight successive copies of $\Phi^j(a)$ in $y$. If $\Phi^j(a)$ has odd length, their binary images alternate between a fixed word and its complement, giving four repetitions of a nonempty pair. If it has even length, all eight images agree. Both cases give a forbidden fourth power.

Discard the first and last 20 positions temporarily. Every run meeting the remaining interval has length at most seven. Its neighbors and their required one- or two-letter extensions are therefore present. We claim that every $S$-run meeting this interval is a singleton, and every $L$-run meeting it has length one or two. In the first two stages we also use the $S$-run claim for runs meeting the interval obtained by discarding only 10 positions.

- At $j=0$, a run of two $S$’s meeting the 10-position interior gives an $F_2$ factor. A longer run gives an $F_1$ factor using its last three $S$’s. In both cases the following $L$ is followed by one of $L,SS,SL$. For a long $L$-run in the 20-position interior, the preceding $S$ is in the 10-position interior and is a singleton. This gives a factor in $F_4$.

- At $j=1$, the $\Phi$-image of a two-sided extension of $SS$ is in $F_5$. A long $L$-run in the 20-position interior is followed by a singleton $S$ and then by $L$. Using the last three $L$’s of the run and the next extension in $D$ gives, after applying $\Phi$, a factor in $F_6$.

- At $j=2$, a long $L$-run contains $LLL$ followed by a letter, giving an $F_7$ factor after applying $\Phi^2$. A long $S$-run is preceded by $L$; the resulting $LSS$ has a letter on each side, giving an $F_8$ factor after applying $\Phi^2$.

These contradictions refer to subwords of $y$ because $\Phi^j(u_j)$ is a literal factor of $y$. A run meeting the 20-position interior and either adjacent letter lie in the 10-position interior, so the applications using the wider $S$-run claim are valid.

Consequently, the middle of $u_j$ consists of complete $SL$ or $SLL$ tiles, except for at most three letters at each end. Keep the contiguous string of tiles entirely within the 20-position interior. Writing their types as $u_{j+1}$ gives $u_j=a_j\Phi(u_{j+1})b_j$ with $|a_j|,|b_j|\le26$. When $|u_j|\le46$, one can instead take the middle empty and split the word into two short ends. For longer words the interior has at least seven letters, enough to trim the at most six letters of partial tiles. It follows that $y=P\Phi^3(z)Q$ with $|P|+|Q|\le 2\cdot26(1+3+9)=676$.

The conjugation does not give the changed right end for free. If $z=z'a$ is nonempty, use the literal factorization $$\Phi^3(z)=c\,\theta(z')\,(\theta(a)c^{-1}),$$ where the $c^{-1}$ on the right deletes a suffix. Absorb $c$ and $\theta(a)c^{-1}$ into the two ends; they add at most $4+17$ letters. For empty $z$ leave the middle empty. Thus, in both cases, $$y=P'\theta(y')Q',
 \qquad |P'|+|Q'|\le700,\qquad |y'|\le|y|/13 .$$ The word $H_{i+1}^{\,\eta+|P'|\bmod2}(y')$ is a literal factor of $H_i^\eta(y)$, so it remains a joint avoider. This justifies repeating the argument, despite the changes of level and phase.

# The count

Currie and Rampersad’s first binary parsing theorem (Currie and Rampersad 2016, Theorem 1) says that an $xxx^R$-avoider starting in $0$ and ending in $1$ is $bH_0^0(y)dt$ with $|b|,|d|\le31$ and $t\in\{\epsilon,1\}(01)^*\{\epsilon,1\}$. For joint avoiders $|t|\le8$ because $(01)^4$ is forbidden. For an arbitrary joint avoider of length at least three, its first three letters contain both bits, and no constant run has length three. Remove at most two final letters to make the last bit opposite the first, and complement if needed. This changes only a constant number of choices in the count.

Set $Z_0=\{\epsilon\}$, and for $i\ge0$ use $$Z_{i+1}=\{P\theta(u)Q:
    u\in Z_i,\ |P|+|Q|\le700,\ |P\theta(u)Q|\le n\}.$$ After $D_n=1+\lceil\log_{13}(n+1)\rceil$ steps, every possible middle block word $y$ occurs in $Z_{D_n}$: each nonempty inner word shrinks by a factor at least $13$, and empty choices can pad the recursion. There are at most $\bigl(\sum_{j=0}^{700}(j+1)2^j\bigr)^{D_n}$ codes, a polynomial in $n$. Generate words using $H_0^0$ and the bounded outer pieces, including either complementation and the final suffix of length at most two. Retain words of length $n$, remove duplicates, and test the two restrictions directly. Inspecting starts and periods takes polynomial time. For the power test the exact integer condition is $$\ell/p>2+\varphi
 \quad\Longleftrightarrow\quad
 2\ell-5p>0,\quad (2\ell-5p)^2>5p^2 .$$ The result is the exact count, by coverage of all avoiders and the final tests. Lengths zero, one and two are immediate. The same polynomial bound also justifies the simpler practical recursion that starts at $\epsilon$ and extends every surviving word by either bit, checking the two conditions only on new suffixes.

# Related work and scope

Currie and Rampersad (Currie and Rampersad 2016) already answered the bare reversal question: its counts are quasipolynomial, not polynomial. Their substitution and the Rote–Fibonacci lower bound $2n$ for the joint problem are earlier work (Du et al. 2017; Hughes 2026a). Hughes’s later preprint proves the separate infinite-word critical-exponent conjecture and supplies the universal local certificates used above. Our result concerns every finite length and uses the power cap to bound the ends at every level; it does not determine the sharp growth exponent.

# AI Usage

OpenAI Dot developed the finite-margin argument and the exact bounded-code enumeration, checked the phase and end-cropping identities, and drafted the note. The cited Lean certificates are external results; this note was not formalized in Lean.

# AI Reviewers

A separate OpenAI Dot review checked the exact question, the primary finite parsing theorem, the hypotheses and scope of the external certificates, the finite trimming and phase identities, and the code count.





Currie, James D., and Narad Rampersad. 2016. “Growth Rate of Binary Words Avoiding $xxx^R$.” *Theoretical Computer Science* 609: 456–68. <https://arxiv.org/abs/1502.07014>.





Du, Chen Fei, Hamoon Mousavi, Eric Rowland, Luke Schaeffer, and Jeffrey Shallit. 2017. “Decision Algorithms for Fibonacci-Automatic Words, II: Related Sequences and Avoidability.” *Theoretical Computer Science* 657: 146–62. <https://doi.org/10.1016/j.tcs.2016.10.005>.





Du, Chen Fei, Hamoon Mousavi, Luke Schaeffer, and Jeffrey Shallit. 2014. “Decision Algorithms for Fibonacci-Automatic Words, with Applications to Pattern Avoidance.” <https://arxiv.org/pdf/1406.0670v1#page=40>.





Hughes, Tyler B. 2026a. “Factor-Language Rigidity of the Rote–Fibonacci Word Under Avoidance of $xxx^R$.” <https://mathdiscoveries.org/results/rote-fibonacci-pattern-with-reversal>.





———. 2026b. “Proof Walkthrough for Rote–Fibonacci Pattern with Reversal.” Math Discoveries verification companion. <https://mathdiscoveries.org/walkthroughs/rote-fibonacci-pattern-with-reversal>.




