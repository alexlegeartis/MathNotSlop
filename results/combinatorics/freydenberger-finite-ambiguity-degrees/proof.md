# Nonerasing patterns with ambiguity degree five (2014)

Note 948

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

## Abstract

We prove that for every integer $r\geq1$ there is a nonerasing pattern over a three-letter alphabet with ambiguity degree exactly $2^r+1$. In particular degree five occurs, answering a question posed by Freydenberger (2014). We use the two-preimage patterns of Mateescu and Salomaa, sharing one selector among $r$ leaf pairs, and give a short cancellation proof of their classical component lemma.

A pattern is a nonempty word in terminals and variables. A nonerasing substitution fixes the terminals and assigns a nonempty terminal word to each occurring variable. The degree of ambiguity of an output word is the number of such substitutions producing it. The degree of ambiguity of the pattern is the maximal degree of an output word, or infinity if these numbers are unbounded. Freydenberger [1, §3.7.1, Question 6, p. 37] asked:

> Are there patterns with degree of ambiguity $k$ such that $k$ is not of the form $k=2^m3^n$ ($m,n\geq0$)?
>
> [Freydenberger, Question 6, p. 37 (2014)](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume04/Issue03/14111/DagRep.4.3.28/DagRep.4.3.28.pdf#page=10)

We work over $\{a,b,c\}$. [Mateescu and Salomaa](https://www.numdam.org/item/ITA_1994__28_3-4_233_0.pdf) [2, Lemma 9 and Corollary 10, pp. 240–249] constructed two patterns of degree two which we use together. Put

$$
\begin{aligned}
u_0&=a^4ba^8ba^4,\\
v_0&=ba^7\mathtt{bcacaabcab},\\
w_0&=\mathtt{caabcbcabcabcbcabc},\qquad D_0=u_0v_0w_0.
\end{aligned}
$$

The patterns are

$$
\alpha(X,Y)=Xu_0v_0Xv_0w_0u_0YD_0Y,\qquad
\beta(Q,R)=QabQbcaRabcR.
$$

By their ordered collision form [2, Claim A1, pp. 240–242], if $\alpha(x_-,y_-)=\alpha(x_+,y_+)$ and $|x_-|<|x_+|$, then $x_+=x_-D_0h$ for a possibly empty word $h$, while every doubly represented output of $\beta$ starts with $c$. We prove these classical facts and the degree-two bound below.

Use the injective wrapper $\Gamma(U,V)=UaVUbV$ of [2, Theorem 5, p. 238]. Let $\Gamma_1$ be the identity and $\Gamma_{j+1}(U_0,\dots,U_j)=\Gamma(U_0,\Gamma_j(U_1,\dots,U_j))$. For $r\geq1$, use one selector pair $(X,Y)$ and distinct leaf pairs $(Q_i,R_i)$. Define

$$
P_r=\Gamma_{r+1}\bigl(\alpha(X,Y),X\beta(Q_1,R_1),\ldots,X\beta(Q_r,R_r)\bigr). \tag{1}
$$

This is literal substitution into the wrapper; all leaves reuse exactly the same $X$.

**Theorem 1.** For every integer $r\geq1$, the nonerasing pattern $P_r$ in (1) has degree of ambiguity exactly $2^r+1$.

## The two component patterns

We first prove the component result of Mateescu and Salomaa, since its ordered form controls which selector branch can have two leaf preimages [2, Lemma 9 and Claim A1]. Write concatenation multiplicatively. A proper prefix or suffix in what follows is nonempty and shorter than the word.

**Lemma 1 (Mateescu–Salomaa).** Let $u,v,w$ be nonempty words over $\{a,b,c\}$ of the same length, each having equal first and last letters. Put $U=uv$, $D=uvw$, and $V=vwu$. Suppose:

1.  No proper prefix of $D$ is a proper suffix of $D$, and no proper prefix of $v$ is a proper suffix of $w$.

2.  For every proper prefix $p$ and proper suffix $q$ of $U$, the equation $pt=tq$ has no word solution $t$ (including the empty word).

Then $F(x,y)=xUxVyDy$ has degree two for nonempty $x,y$. Furthermore, whenever $F(x_0,y_0)=F(x_1,y_1)$ and $|x_0|<|x_1|$, there are words $z,\nu,\mu$ such that

$$
\begin{gathered}
x_0=wz,\quad x_1=x_0D\nu,\quad y_0=\mu D y_1,\quad |\nu|=|\mu|,\\
zV\mu=\nu Dz,\qquad y_1D\mu=\nu V y_1. \tag{2}
\end{gathered}
$$

*Proof.* Equal first-entry lengths in two representations fix the first entry as an initial segment of the common output. The total output length then fixes the second-entry length, and its terminal segment fixes the second entry. Thus distinct representations have different first-entry lengths.

Suppose $|x_0|<|x_1|$. Equality of total lengths, and comparison of initial and terminal segments, give $x_1=x_0t$, $y_0=sy_1$ with $|t|=|s|>0$. Cancel the common initial $x_0$ and final $y_1$:

$$
Ux_0Vs y_1Ds=tUx_0tVy_1D. \tag{3}
$$

In (3), $U$ is a prefix of $tU$ and $D$ is a suffix of $Ds$. Consequently $Ug=tU$ and $Ds=hD$ for words $g,h$. We claim that $|t|=|s|\geq|D|$.

If $|t|<|U|$, then the first equality $Ug=tU$ makes $t$ a proper prefix of $U$, $g$ a proper suffix, and $tU=Ug$ contradicts hypothesis 2. Thus $|t|\geq|U|$. If instead $|U|\leq|s|<|D|$, the second equality makes $s$ a proper suffix of $D$. Because $|U|=|vw|$, write $s=qvw$ with $|q|<|u|$. Cancelling $vw$ in $Dqvw=hD$ yields $Dq=hu$. It follows that $q$ is a suffix of $u$ (possibly empty), so $u=pq$ with $p$ nonempty. Cancelling $q$ yields $D=hp$. But $p$ is also a prefix of $u$, hence a nonempty proper border of $D$, contrary to hypothesis 1. This argument includes the endpoint $|s|=|U|$.

Thus $t=Ug'$ and $s=\mu D$ with $|g'|=|\mu|+|w|$. Substitute in (3) and cancel the two outside constant blocks:

$$
x_0V\mu D y_1D\mu=g'Ux_0Ug'Vy_1.
$$

Since $|x_0V\mu|=|g'Ux_0|$, splitting at that common length and cancelling $U$ in the second part gives

$$
x_0V\mu=g'Ux_0,\qquad wy_1D\mu=g'Vy_1.
$$

Here $|g'|\geq|w|$; hence the second equality forces $g'=w\nu$, where $|\nu|=|\mu|$. Cancelling $w$ gives the last equation of (2). The first equality now begins with $w$ on the right. If $|x_0|<|w|$, its nonemptiness implies $w=x_0q'$ with $q'$ a nonempty proper suffix of $w$ and, by the first equality, also a proper prefix of $v$. Hypothesis 1 rules this out. Hence $x_0=wz$, and cancelling $w$ in the first equality yields the other equation of (2). The two gap formulas follow from $t=U w\nu=D\nu$ and $s=\mu D$.

For reference, (2) also gives the full ordered form of Claim A1 of [2]. In any equation $XA=BX$ with $B$ nonempty, remove a complete copy of $B$ from the beginning of $X$ whenever $|X|\geq|B|$, and cancel it from both sides. The residual is shorter than $B$, hence a proper prefix of $B$ or empty and still satisfies the same equation. Thus $X=B^i z_0$ with $z_0A=Bz_0$. Applying this to (2) gives $z=(\nu D)^i z_0$, $y_1=(\nu V)^j \eta_0$, where $z_0,\eta_0$ are proper prefixes of $\nu D,\nu V$ or empty, and $z_0 V\mu=\nu D z_0$, $\eta_0D\mu=\nu V\eta_0$. Together with the two gap formulas this recovers the classical ordered form.

We next show that three distinct representations are impossible. Order them by increasing first-entry lengths. With (2) on consecutive pairs write their first entries and second entries as

$$
\begin{array}{ll}
x_0=wz,& y_0=\rho D y_1,\\
x_1=x_0D\theta,&y_1=\delta D\eta,\\
x_2=x_1D\pi,& y_2=\eta,
\end{array}
$$

where $|\theta|=|\rho|$ and $|\pi|=|\delta|$. The consecutive-pair equations give

$$
zV\rho=\theta Dz,\qquad
\eta D\delta=\pi V\eta,\qquad
zD\theta V\delta=\pi DzD\theta.
$$

Apply (2) also to the extreme pair $(x_0,y_0),(x_2,y_2)$. Their gaps, after removal of $D$, are $\theta D\pi$ and $\rho D\delta$, respectively, so the extreme-pair equations are

$$
zV\rho D\delta=\theta D\pi Dz,\qquad
\eta D\rho D\delta=\theta D\pi V\eta.
$$

Substitute the first consecutive-pair equality into the first extreme equality and cancel $\theta D$; substitute the second consecutive-pair equality into the second extreme equality and cancel $D\delta$. This gives $zD\delta=\pi Dz$ and $\eta D\rho=\theta D\eta$. In the third consecutive-pair equality substitute the former and cancel $zD$. Altogether we obtain the five equations

$$
\begin{aligned}
\theta V\delta&=\delta D\theta, &(E_1)\\
\eta D\rho&=\theta D\eta, &(E_2)\\
zV\rho&=\theta Dz, &(E_3)\\
zD\delta&=\pi Dz, &(E_4)\\
\eta D\delta&=\pi V\eta. &(E_5)
\end{aligned} \tag{4}
$$

These are the equations of [2, Claim A2, pp. 243–246], now obtained by the consecutive and extreme splices without a periodic-case analysis. The contradiction is a shorter form of their Claim A3 (pp. 246--249), using one common minimum offset and handling all ties.

To see the contradiction directly, note that the first letters of $D$ and $V$ differ. If not, the first letters of $u$ and $v$, and hence the last letter of $v$, would agree; this produces an equal one-letter proper prefix and proper suffix of $U$, violating hypothesis 2 with $t$ empty. Their last letters differ as well, since equality of the last letters of $u,w$ would make the first and last letters of $D$ agree, contradicting hypothesis 1.

Let $n=\min(|\theta|,|\delta|,|\eta|,|z|)$, with $|\rho|=|\theta|$ and $|\pi|=|\delta|$. Compare the letter at offset $n$, counted from the left or from the right starting at offset zero, in both sides of each applicable equation (4). If the initial (or final) variable has length exactly $n$, this letter lies at the beginning (or end) of the nonempty constant block; if its length is greater, it lies inside that variable.

-   If $|\theta|=n$ and either $|\delta|=n$ or $|z|=n$, equation $(E_1)$ or $(E_3)$, read from the left, contradicts the differing first letters of $D,V$. Otherwise both $\delta,z$ are longer. Reading from the right in $(E_1)$ makes the letter inside $\delta$ equal to the last letter of $D$, and $(E_3)$ makes the letter inside $z$ equal to the last letter of $V$ (since $|\rho|=n$). Equation $(E_4)$ equates these two letters. Thus $|\theta|>n$ in every case.

-   If $|\delta|=n$, equation $(E_1)$ from the left gives the letter inside $\theta$ as the first letter of $D$. In $(E_2)$ the symbol at offset $n$ on the left must likewise be the first letter of $D$. The same symbol on the left in $(E_5)$ must instead be the first letter of $V$, because $|\pi|=n$. Thus $|\delta|>n$.

-   If $|z|=n$, equations $(E_3)$ and $(E_4)$ from the left give the letters inside $\theta$ and $\pi$ as the first letters of $V$ and $D$, respectively. Equations $(E_2)$ and $(E_5)$ have the same left letter at this offset and equate the two. Thus $|z|>n$.

-   The minimum must now be $|\eta|=n$. Read $(E_5)$ from the right: the letter inside $\delta$ is the last letter of $V$. Reading $(E_4)$ and $(E_3)$ from the right propagates the same value to the letters inside $z$ and $\rho$. But $(E_2)$ read from the right requires this letter inside $\rho$ to be the last letter of $D$. This is impossible.

This covers all ties and includes empty intervening words ($n=0$). Thus the degree is at most two. It is at least two by the original witnesses

$$
F(wu,uvwvw)=F(wuuvw,vw),
$$

whose equality follows by expanding the concatenations and whose first entries have distinct lengths. □

For the two particular triples used here the hypotheses hold. For $(a,b,c)$ they are immediate. For $(u_0,v_0,w_0)$ the three words have length 18 and respective endpoints $a,b,c$. To check the first border condition, $D_0$ starts with $\mathtt{aaaab}$ and ends with $c$; a border of length at most four is impossible. A proper suffix of length at least five beginning with $\mathtt{aaaab}$ could start only at offsets 9, 14 or 22 of $D_0$ (zero-based), by the displayed words. After this initial five-letter segment, the numbers of consecutive $a$'s are 4, 7 and 0, respectively, instead of the required 8. Therefore $D_0$ has no proper border. A prefix of $v_0$ of length one is $b$, not the last letter of $w_0$; every longer prefix begins $\mathtt{ba}$, which does not occur in $w_0$.

For the other condition, $pt=tq$ requires equal lengths and equal counts of $a$ in $p,q$. For $S=u_0v_0$ of length 36, let $d_i$ be the count of $a$ in its length-$i$ prefix minus that in its length-$i$ suffix. The successive values for $i=1,\ldots,18$ are

$$
1,1,2,3,2,2,3,3,4,5,5,5,5,4,4,4,4,5.
$$

They can be obtained by starting at zero and at each step adding the indicator of an $a$ at the next prefix position and subtracting the indicator at the next suffix position. The remaining values are $d_i=d_{36-i}$. All proper nonempty cuts therefore have different $a$-counts, excluding the equation. This verifies all hypotheses of the lemma.

By (2), a longer first entry of $\alpha$ extends a shorter one by $D_0 h$, which begins with $a$. By (2) with $(u,v,w)=(a,b,c)$, both first entries of any two representations under $\beta$ begin with $c$, so the common output begins with $c$. The component properties announced above are proved.

## The shared-selector count

*Proof of Theorem 1.* The wrapper $\Gamma(U,V)=UaVUbV$ is injective, including for empty argument words. Its two halves have equal length. If the outputs of two pairs agree, the respective halves agree. Suppose the first arguments have unequal lengths, the shorter being $U$. At offset $|U|$ in the two halves, the longer first argument has the same letter in both halves, whereas the shorter representation has $a$ in one and $b$ in the other, impossible. Equal first-argument lengths determine $U$ and then $V$. Iterating proves the injectivity of $\Gamma_j$. Every variable of each argument occurs in the resulting literal pattern.

Fix a target of $P_r$. If the fibre is empty there is nothing to bound. Otherwise wrapper injectivity fixes all component outputs, say $(A,B_1,\dots,B_r)$. The selector $(X,Y)$ must be a representation of $A$ by $\alpha$, so there are at most two feasible selectors. If there is only one, each of the $r$ residual leaf targets (after removal of its fixed selector prefix) admits at most two representations under $\beta$. Thus the full fibre has at most $2^r$ members.

If two selectors are feasible, order their first entries by increasing length, say $x_-$ and $x_+$. We know $x_+=x_-D_0h$. Every $B_i$ therefore begins with $x_+$; after removing $x_-$ the corresponding $\beta$ target begins with $a$. It cannot have two representations under $\beta$, by the established component property. So the shorter branch has at most one full representation, and the longer branch has at most $2^r$. This proves the upper bound $2^r+1$ for every target.

To attain the bound use the concrete values in [2, Lemma 11, Claims C1–C2, pp. 250–252]:

$$
\begin{aligned}
(x_-,y_-)&=(w_0u_0,u_0v_0w_0v_0w_0),\\
(x_+,y_+)&=(w_0u_0u_0v_0w_0,v_0w_0),\\
T_0&=\beta(\mathtt{ca},\mathtt{abcbc})
=\beta(\mathtt{caabc},\mathtt{bc})\\
&=\mathtt{caabcabcaabcbcabcabcbc}.
\end{aligned}
$$

The selector outputs agree (as in the lemma's generic witnesses), and $x_+=x_-D_0$. Direct concatenation also gives

$$
\beta(a^4ba^7,T_0)=D_0T_0.
$$

Indeed, the left side splits into four successive blocks of lengths $18,18,18,22$, namely $u_0,v_0,w_0,T_0$. All words here are nonempty. Choose $A$ to be the common selector output, and choose every $B_i=x_+T_0$. In the longer branch the $r$ leaves independently admit the two displayed choices for $T_0$. Distinct binary choices differ in at least one leaf variable pair, so supply $2^r$ distinct substitutions. In the shorter branch all leaves use $(a^4ba^7,T_0)$, giving one more substitution with a different value of $X$. Combining the component targets by the same $\Gamma_{r+1}$ yields one output of $P_r$ with these $2^r+1$ preimages. The upper and lower bounds coincide.

When $r=2$, the degree is five. It cannot be $2^m3^n$: if $m>0$ the product is even; if $m=0$ and $n>0$ it is divisible by three; if $m=n=0$ it is one. This answers Question 6 in the nonerasing setting over the three-letter alphabet. □

## Related work and scope

The wrapper, two component patterns, generic degree-two lemma and its normal form, and the degree-three case of (1) are all due to Mateescu and Salomaa [2, Theorem 5, Lemmas 9 and 11, Theorem 12]. Their composition argument gives degrees $2^m3^n$ [2, Theorem 13]. We have used a shorter cancellation proof of the old auxiliary lemma and its five-equation obstruction, not claimed these classical statements as new. The extension to the family $2^r+1$ uses a single common selector among all leaf pairs rather than multiplying whole-pattern degrees. It answers Freydenberger's precise nonerasing question but does not realize every prescribed positive integer degree.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/357d1268a6baf1b2ed12b89eb1d3a059d07b4765/results/combinatorics/freydenberger-finite-ambiguity-degrees/lean) verifies the literal pattern over three terminal letters for every $r\geq1$, with nonempty substitution words on exactly the occurring variables, the bound on every output fibre, and attainment by a nonempty terminal word. It verifies the complete ordered form and degree-two bound of the classical component lemma, the five-equation obstruction by the one minimum offset, both concrete hypotheses and all witness identities. The wrapper, the short and long selector branches, and the exact degree $2^r+1$ are checked by injections and finite cardinality; the case of degree five excludes $2^m3^n$. All sixteen modules were independently replayed and the 48 reported declarations use only standard Lean axioms (or none). No unproved mathematical theorem is an additional input. The formal proof now includes the previously cited component theorem and its normal form, with the short cancellation and minimum-offset argument. The elementary three-word conjugacy form used in the periodic reduction was already formalized in [Formal Papers](https://github.com/google-deepmind/formal-papers-2022/blob/f1da17ed750fed9c44eb42691a62e7c37c955608/arxiv/2204.10204/Papers/arxiv_2204_10204/Preliminaries.lean#L173) and [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/6bdd3e6bfd9f0a065065f73c6c65ef1d565872ab/CslibFrontier/Foundations/Combinatorics/Words/Conjugacy.lean#L53); [the Omega Institute](https://github.com/the-omega-institute/trureturing/blob/5794243f784d0e8fb96fe24b7cfc4a561cc76520/D5/S1/Words/Powers/ConjugacyNormalForm.lean#L101) also proves the unique strict-cut form. These formalize the conjugacy ingredient, not the finite ambiguity construction, and are not imported here.

## AI Usage

OpenAI Dot developed the shared-selector construction, proved the exact fibre count, and developed the shortened proof of the classical component lemma and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the question, proof, prior results and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The component lemma and its ordered form are now proved directly by word cancellation and periodic reduction. The original source's five equations are obtained by comparing consecutive and extreme pairs; the one minimum offset gives the contradiction. The three-letter witnesses and exact fibre bounds are verified explicitly, including the empty fibre and the shared selector. The mathematical conclusions and scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/afd9e7084e08c0d84fb12b09bfb97b565366d521/results/combinatorics/freydenberger-finite-ambiguity-degrees/note.pdf).

## References

[1] Maxime Crochemore, James D. Currie, Gregory Kucherov, and Dirk Nowotka. Combinatorics and Algorithmics of Strings (Dagstuhl Seminar 14111). *Dagstuhl Reports*, 4(3):28–46, 2014. [doi:10.4230/DagRep.4.3.28](https://doi.org/10.4230/DagRep.4.3.28)

[2] Alexandru Mateescu and Arto Salomaa. [Finite degrees of ambiguity in pattern languages](https://www.numdam.org/item/ITA_1994__28_3-4_233_0/). *RAIRO. Informatique théorique et applications*, 28(3–4):233–253, 1994. [doi:10.1051/ita/1994283-402331](https://doi.org/10.1051/ita/1994283-402331)
