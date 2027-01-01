# A full asymptotic for the powered Catalan numbers (2005)

Alexey Kravatskiy  
Research led by OpenAI Dot  
Note 900. First published 23 December 2026; revised 1 January 2027.

**Abstract.** We prove a full asymptotic equivalent, including its prefactor, for the number of permutations avoiding the vincular pattern $1$–$23$–$4$, as requested by Elizalde (2005). An anonymous October 2026 report already proves this equivalent and higher-order corrections; Huilgolkar and Zixuan He also obtained the equivalent before the December 23 version of this note. We formalize a version of Huilgolkar's positive-moment argument using the Touchard asymptotic and an elementary moment squeeze. The same formula applies to the equinumerous $23$–$1$–$4$ class.

Let $p_n$ count permutations $\pi$ of $[n]=\{1,\ldots,n\}$ avoiding an increasing quadruple at positions $i<j<j+1<k$, with $p_0=1$. Elizalde [6, Section 6] bounded the growth of these avoiders but left their precise asymptotics open in Section 7 ([arXiv v1 p. 12](https://arxiv.org/pdf/math/0505254v1#page=12); published p. 153). We treat this pattern, denoted $1$–$23$–$4$, not the separate $12$–$34$ branch of his question. Callan [4] proved an exact recurrence, and Beaton, Bouvel, Guerrini and Rinaldi [3] named these counts the powered Catalan numbers. Elizalde's Proposition 6.5 gives equality with the $1$–$32$–$4$ count; Beaton and Britt [2, Theorem 1.5 and Lemma 1.2] proved equality with the $23$–$1$–$4$ count as well.

An earlier anonymous report, *Precise asymptotics of the powered Catalan numbers* [1, Theorem 1.1], is dated 1 October 2026 and recorded in the ProveIt repository on 2 October. It already obtains the equivalent below by the Bessel spectral mechanism later used in our first version, and proves higher-order corrections. The factorial-average quotient appeared in Zixuan He's [8] enumeration work on 3 December; Huilgolkar [9] gave the equivalent by positive moments on 5 December and He [7] by pole extraction on 20 December. We present a formally verified version of Huilgolkar's argument relative to the cited classical inputs, not a historically new resolution.

**Theorem.** For each nonnegative integer $n$, let $h_n\ge e$ be the unique solution of $h_n(\log h_n-1)=n$. As $n\to\infty$,
\[
 p_n\sim
 \frac{e^{h_n-2}(h_n/e)^n}
 {\sqrt{2\pi}\,h_n^{3/2}\sqrt{\log h_n}}.
\]
Equivalently, for $n>0$ write $w=W(n/e)$ for the positive solution of $we^w=n/e$ and $h_n=n/w$; the denominator has $\sqrt{1+w}$ in place of $\sqrt{\log h_n}$. The formula also holds for the $23$–$1$–$4$-avoider count.

**Proof.** Callan's recurrence [4, Equation (1), p. 1] gives $p_n=\sum_{k=0}^n c_{n,k}$, with $c_{0,0}=1$, $c_{n,0}=0$ for $n>0$, and $c_{n,k}=0$ for $k>n$. For $1\le k\le n$,
\[
c_{n,k}=c_{n-1,k-1}+k\sum_{j\ge k}c_{n-1,j}.
\]
Thus a label $j$ has one successor with label $j+1$ and $i$ successors with label $i$ for each $1\le i\le j$. Let $g_d(j)$ count $d$ continuation steps from $j$; then $g_0(j)=1$ and
\[
g_{d+1}(j)=g_d(j+1)+\sum_{i=0}^j i g_d(i),\qquad p_{d+1}=g_d(1).
\]
The last equality counts the same paths forwards and backwards: $\sum_k c_{n+1,k}g_m(k)=\sum_j c_{n,j}g_{m+1}(j)$, with sums restricted by the support of $c$. At $n=0$, one first step takes label zero to label one.

The unbounded range of labels makes this recurrence difficult to estimate directly. To replace it by a scalar convolution, let $P_{d,m}$ be the coefficients of $z^d$ in $\prod_{i=0}^{m-1}(1-iz)^{-1}$. They satisfy $P_{0,m}=1$, $P_{d,0}=0$ for $d>0$, and
\[
P_{d+1,m}=\sum_{i<m}iP_{d,i+1},\quad
P_{d+1,m+1}=P_{d+1,m}+mP_{d,m+1}.
\]
Induction gives $0\le P_{d,m}\le m^{2d}$ (with $0^0=1$). Define $Q_{d,j}=\sum_{k\ge0}P_{d,j+k}/k!$. The bound ensures absolute convergence for fixed $d,j$, and $Q_{0,j}=e$. Shifting the factorial in the sum gives
\[
\sum_{k\ge0}kP_{d,j+k}/k!=Q_{d,j+1},
\qquad Q_{d+1,j+1}=Q_{d+1,j}+jQ_{d,j+1}+Q_{d,j+2}.
\]
Set $d_0=e$, $d_{m+1}=Q_{m+1,0}-Q_{m,1}$, $b_m=Q_{m,1}$, $f_m=g_m(1)$. Telescoping the last equality yields
\[
Q_{m+1,j}=d_{m+1}+Q_{m,j+1}+\sum_{i=0}^j iQ_{m,i}.
\]
Induction on $m$, using the recurrence for $g$, now gives $Q_{m,j}=\sum_{i=0}^m d_i g_{m-i}(j)$. Indeed the term $i=m+1$ in the convolution at the next degree is $d_{m+1}$ and the other terms combine by the recurrence. At $j=1$ this becomes the desired scalar recursion:
\[
e f_m=b_m-\sum_{i=1}^m d_i f_{m-i}.\tag{1}
\]
This is the coefficient version of the earlier quotient. Indeed, writing $Q_j(z)=\sum_{d\ge0}Q_{d,j}z^d$, He's normalized averages are $V_i=e^{-1}Q_{i+1}$ [8, Equation (3)]; the identity $Q_1-Q_0=zQ_2$ shows that his denominator $(1-z)V_0-zV_1=e^{-1}(Q_0-zQ_1)$. His univariate formula [8, Equation (7)] is consequently $1+zQ_1/(Q_0-zQ_1)=\sum_{n\ge0}p_nz^n$, precisely the quotient represented by (1). We will show that the nonconstant convolution is asymptotically negligible, following Huilgolkar's positive-moment method.

The coefficient $P_{m,k+1}$ is the Stirling number of the second kind $\left\{\begin{smallmatrix}k+m\\k\end{smallmatrix}\right\}$. For completeness its explicit expression
\[
P_{m,k+1}=\sum_{j=0}^k \frac{(-1)^{k-j}j^{k+m}}{j!(k-j)!}
\]
follows without a generating-function convergence assumption: the alternating sum $A_{r,k}=\sum_{j=0}^k(-1)^{k-j}j^r/(j!(k-j)!)$ satisfies $A_{r+1,k+1}=(k+1)A_{r,k+1}+A_{r,k}$ by termwise algebra. Its zero row follows from the binomial theorem, and the recurrence gives $A_{r,k}=0$ for $k>r$ and $A_{k,k}=1$. Comparing with the recurrence for $P$, including $P_{0,k+1}=1$ and $P_{m,1}=0$ for $m>0$, proves the formula by induction on $m,k$; use $0^0=1$.

Put
\[
R_{j,l}=\frac{j^l j!}{(j+l)!},\quad L_j=\sum_{l\ge0}\frac{(-1)^l R_{j,l}}{l!},\quad v_j=\frac{j^j}{(j!)^2}L_j.
\]
In the sum for $b_m$, substitute the explicit formula and set $k=j+l$. This reindexing is absolutely convergent: $0\le R_{j,l}\le1$, and $j^j/j!\le e^j$ by the exponential series, so the absolute pair terms are dominated by $(j^me^j/j!)/l!$, a summable product. Consequently
\[
b_m=\sum_{j\ge0}v_j j^m.\tag{2}
\]
Here $v_0=1$; for $m>0$ its contribution is zero. Since $R_{j,0}=1$ and $R_{j,l+1}=R_{j,l}j/(j+l+1)$, the alternating-series bounds give $1-j/(j+1)\le L_j\le1$. In particular all $v_j>0$ (including $v_0=1$). For fixed $l$, $R_{j,l}\to1$; the uniform alternating remainder bound $1/N!$ after $N$ terms shows $L_j\to e^{-1}$. Stirling's formula [10, §5.11(i), Equation (5.11.3)] therefore implies
\[
v_j\sim\frac{e^{-1}}{\sqrt{2\pi}}\frac{e^j}{j!\sqrt j}.\tag{3}
\]

The positivity in (2) is crucial. Let $S_m=\sum_{j\ge1}j^m e^j/j!$ and $C_m=\sum_{j\ge1}j^m e^j/(j!\sqrt j)$. The ratio in (3) transfers to their moments: $b_m/C_m\to e^{-1}/\sqrt{2\pi}$. To justify this, compare the weights within any relative tolerance beyond a fixed cutoff. Each of the finitely many remaining powers $j^m$ is $o(C_m)$, because a single larger, positively weighted atom $k>j$ gives $C_m\ge (e^k/(k!\sqrt k))k^m$.

We next estimate $C_m/S_m$ without a second saddle calculation. Write
\[
\Phi_m(x)=m\log x-x\log x+2x.
\]
Let $F(x)=x(\log x-1)$. For $e\le x\le y$, the elementary inequality $\log(x/y)\le x/y-1$ gives $y\log(y/x)\ge y-x$. Thus
\[
F(y)-F(x)=(y-x)(\log x-1)+y\log(y/x)\ge y-x.
\]
Since $F(e)=0$ and $F(e+m)\ge m$, continuity and strict increase give the unique $h_m\ge e$ with $F(h_m)=m$. These roots are strictly increasing to infinity and $0<h_{m+1}-h_m\le1$. They maximize $\Phi_m$: for $x>0$, write the difference from $\Phi_m(h_m)$ as
\[
m\log(x/h_m)-(x-h_m)\log h_m+x\log(h_m/x)+2(x-h_m).
\]
The first term is at most $(\log h_m-1)(x-h_m)$ and the third is at most $h_m-x$, again by $\log t\le t-1$. The sum is therefore nonpositive. In particular $h_{m+1}/h_m\to1$ and $\log h_{m+1}/\log h_m\to1$. Evaluating each consecutive maximum at the other's maximizer gives
\[
\log h_m\le\Phi_{m+1}(h_{m+1})-\Phi_m(h_m)\le\log h_{m+1}.
\tag{4}
\]

The asymptotic of Touchard polynomials at fixed $x=e>0$ is given by Paris [11, Theorem 1, Equation (3.5), arXiv v1 p. 8], who also credits an equivalent leading term to Douglas (1965) and the Lambert $W$ connection to Vinogradov (2013). By its defining series [11, Equation (1.1)], for $m>0$ the Touchard polynomial satisfies $T_m(e)=e^{-e}S_m$. Paris's leading term at $N=m+1$ is
\[
T_m(e)\sim \frac{m!\,\exp(-e+h_{m+1})}
{\sqrt{2\pi(m+1)\log h_{m+1}}\,(\log h_{m+1}-1)^m}.
\]
Substitution of $\log h_{m+1}-1=(m+1)/h_{m+1}$ and Stirling's formula first gives
\[
 S_m\sim
 \frac{\exp(\Phi_{m+1}(h_{m+1}))}{h_{m+1}\sqrt{\log h_{m+1}}},
\]
because $\exp(\Phi_j(h_j))=\exp(h_j)(h_j/e)^j$ and $(1+1/m)^m\to e$. Using (4) and $h_{m+1}/h_m\to1$ removes the shift:
\[
S_m\sim \frac{\exp(\Phi_m(h_m))}{\sqrt{\log h_m}}.\tag{5}
\]
Equations (4) and (5) imply both $S_{m+1}/(h_mS_m)\to1$ and $h_m S_{m-1}/S_m\to1$.

For every $x>0$,
\[
\frac{3-x}{2}\le x^{-1/2}\le\frac{1+x^{-1}}2.
\]
The inequalities follow by multiplying by the positive denominators and factoring $(\sqrt x-1)^2(\sqrt x+2)$ and $(\sqrt x-1)^2$, respectively. Apply them at $x=j/h_m$ under the probability weights $j^m e^j/(j!S_m)$. Averaging bounds $\sqrt{h_m}C_m/S_m$ between $(3-S_{m+1}/(h_mS_m))/2$ and $(1+h_m S_{m-1}/S_m)/2$. Both converge to one. Together with (3), this proves
\[
\frac{b_m\sqrt{h_m}}{S_m}\to\frac{e^{-1}}{\sqrt{2\pi}},\qquad
\frac{h_m b_{m-1}}{b_m}\to1.\tag{6}
\]
In particular $b_{m-1}/b_m\to0$ and $m b_{m-2}/b_m\to0$, because $m/h_m^2=(\log h_m-1)/h_m\to0$.

It remains to control (1). From the weighted factorial shift, $b_m=\sum_{k\ge0} k P_{m,k}/k!$. For any integer $K\ge1$, the part of $Q_{m,0}=\sum_k P_{m,k}/k!$ with $k\ge K$ is at most $b_m/K$. The finitely many earlier terms are $o(b_m)$: $P_{m,k}\le(k^2)^m$, while (2) supplies a positive atom at an integer greater than $k^2$. Thus $Q_{m,0}/b_m\to0$, and $d_m/b_m\to0$ follows from (6).

The positive moments (2) are log-convex: summing $v_j j^m(b_mj-b_{m+1})^2\ge0$ proves $b_{m+1}^2\le b_m b_{m+2}$. Consequently for $2\le i\le m-2$, $b_i b_{m-i}\le b_2 b_{m-2}$, by the monotonicity of consecutive ratios. Choose $D$ with $|d_i|\le D b_i$ for every $i$. Separating the two endpoints $i=1,m-1$ and the term $i=m$, we have
\[
M_m=\sum_{i=1}^m|d_i|b_{m-i}\le Dm b_2 b_{m-2}+2Db_1b_{m-1}+|d_m|b_0=o(b_m).
\]
For all large $m$, $M_m\le eb_m/2$. Let $K\ge2/e$ also dominate $|f_m|/b_m$ over the finitely many earlier indices. Induction using (1) gives $|f_m|\le Kb_m$: the right hand side is bounded in absolute value by $b_m+KM_m\le eKb_m$. Now $|b_m-e f_m|\le KM_m=o(b_m)$. Hence $f_m/b_m\to1/e$. Finally $p_n=f_{n-1}$; using (5), (6), and $h_n b_{n-1}/b_n\to1$ gives
\[
p_n\sim \frac{e^{-2}S_n}{\sqrt{2\pi}\,h_n^{3/2}}
\sim\frac{e^{h_n-2}(h_n/e)^n}{\sqrt{2\pi}\,h_n^{3/2}\sqrt{\log h_n}}.
\]

For $n>0$, putting $w=\log h_n-1$ gives $we^w=n/e$ and uniqueness identifies $w=W(n/e)$. Thus $\Phi_n(h_n)=(n-h_n)\log h_n+2h_n$, exactly the equivalent written in the first version of this note. Using Beaton–Britt's equality of counts [2, Theorem 1.5 and Lemma 1.2] proves the companion formula. In He's convention $N=n-1$ and $r=h_{n-1}$, the expression is $e^{\Phi_N(r)-2}/\sqrt{2\pi r\log r}$; equation (4) and $r/h_n\to1$ give the same equivalent.

□

## Related work and scope

The October report [1, Theorem 1.1, Equations (1)–(3), Sections 3–7] gives the same Bessel quotient as the 23 December version of our note: its transform $F(t)$ equals $\sqrt t$ times that version's resolvent at $\sqrt t$. It isolates one large node near every integer, obtains the same leading residue weights $e^{-2}k^{k-1}/(k!)^2$, and proves an equivalent with a full expansion to every fixed algebraic order. The original manuscript, which names no author, was recorded in the [archive](https://github.com/VladimirReshetnikov/ProveIt/blob/096ee7b87e751afc0563b7978dd49e9eadc318ae/docs/incoming/oeis-powered-catalan-report.zip) on 2 October at 18:05 UTC; its later standalone file, linked in the bibliography, has the same text. These are repository dates, not claims about the authors or the date of circulation.

He's earlier factorial-average quotient [8, Theorem 1, Equations (3), (7)] answers the exact generating-function question of Cervetti [5, §6, arXiv v1 p. 13] for the equinumerous pattern $1$–$32$–$4$. Huilgolkar's first manuscript [9, Equations (1)–(7)] was recorded on 5 December at 04:02 UTC; his [later version](https://github.com/hrishikeshio/math-proof-collection/blob/1ea68ca16d40d3b7934245a5ca57cabc4ea9b446/powered-catalan-binary/full-asymptotic.md) that day (15:02 UTC) also derives a finite Touchard-polynomial equivalent with a square-root moment estimate, invokes Paris, and uses adjacent Touchard ratios. Our replacement proof uses elementary inequalities for inverse-square-root moments and adjacent maxima instead. It does not formalize the earlier spectral work or its higher-order conclusions. We claim no novelty for the equivalent or the positive-moment method.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a79b1adbb729dac7b6ed29599a0e9da87490344f/results/combinatorics/elizalde-powered-catalan-asymptotics/lean) verifies the exact recurrence-to-convolution reduction, positive moment representation, moment squeeze, asymptotic transfer and Lambert $W$ normalization. For the main statement it takes three previously established results as explicit inputs: Callan's exact count recurrence [4, Equation (1)], Stirling's formula [10, Equation (5.11.3)], and Paris's positive-argument Touchard asymptotic [11, Theorem 1, Equation (3.5)], at $x=e$ and index $m+1$. The companion takes the Beaton–Britt equality of literal avoider counts [2, Theorem 1.5 and Lemma 1.2] as a fourth input. The formalized conclusions are exactly the stated equivalent and its companion.

The existing [Mathlib Stirling theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Stirling.lean#L246) supplies the classical factorial equivalent in a different interface and is not imported here. The earlier [Lean development for Beaton et al.](https://github.com/lefttosolve2/open-math-agents/blob/7426a790cb621c73f53a42942e7291b46604b05b/proofs/arxiv-1808.04114.lean#L8611) concerns their enumeration theorems, not this asymptotic; it is also not imported. All 22 modules of the present development were independently replayed and the ten reported declarations use only standard Lean axioms. The original spectral-operator and Bessel argument is not verified by this formalization.

## AI Usage

OpenAI Dot developed the replacement proof, following Huilgolkar's method, and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior work and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

This replacement proof follows the earlier positive-moment argument of Huilgolkar, incorporating precise prior-work credit, the Touchard estimate and formal verification. The asymptotic equivalent is unchanged; the historical Bessel derivation is not certified here. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4a88f55d2454cfa6a1be25b2a7559988215fb85b/results/combinatorics/elizalde-powered-catalan-asymptotics/note.pdf).

## References

1. [*Precise asymptotics of the powered Catalan numbers*](https://github.com/VladimirReshetnikov/ProveIt/blob/aa7345800f4120265cb10786fad67bc7adc05781/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a113227-powered-catalan/article.tex). 2026.
2. Nicholas Beaton and Nathan Britt. *23–1–4 avoiding permutations and the powered Catalan numbers*. 2026. [arXiv:2612.16039v2](https://arxiv.org/abs/2612.16039v2)
3. Nicholas R. Beaton, Mathilde Bouvel, Veronica Guerrini and Simone Rinaldi. *Enumerating five families of pattern-avoiding inversion sequences; and introducing the powered Catalan numbers*. Theoretical Computer Science, 777:69–92, 2019. [doi:10.1016/j.tcs.2019.02.003](https://doi.org/10.1016/j.tcs.2019.02.003) [arXiv:1808.04114v2](https://arxiv.org/abs/1808.04114v2)
4. David Callan. *A bijection to count 1–23–4-avoiding permutations*. 2010. [arXiv:1008.2375v1](https://arxiv.org/abs/1008.2375v1)
5. Matteo Cervetti. *A generating tree with a single label for permutations avoiding the vincular pattern 1–32–4*. Pure Mathematics and Applications, 30(1):56–62, 2022. [doi:10.2478/puma-2022-0009](https://doi.org/10.2478/puma-2022-0009) [arXiv:2103.00246v1](https://arxiv.org/abs/2103.00246v1)
6. Sergi Elizalde. *Asymptotic enumeration of permutations avoiding generalized patterns*. Advances in Applied Mathematics, 36(2):138–155, 2006. [doi:10.1016/j.aam.2005.05.006](https://doi.org/10.1016/j.aam.2005.05.006) [arXiv:math/0505254v1](https://arxiv.org/abs/math/0505254v1)
7. Zixuan He. [*A multiplicative asymptotic for powered Catalan numbers*](https://worldresearchstate.com/research/papers/WRS-P011056/v/1/paper.pdf). 2026.
8. Zixuan He. [*Nonrecursive enumeration of 1–32–4 avoiders by length and terminal label*](https://worldresearchstate.com/research/papers/WRS-P002284/v/1/paper.pdf). 2026.
9. Hrishikesh Huilgolkar. [*A multiplicative asymptotic for the powered Catalan numbers*](https://github.com/hrishikeshio/math-proof-collection/blob/cb870bb5387c33c7ae728b7058b619e1aa679651/powered-catalan-binary/full-asymptotic.md). 2026.
10. National Institute of Standards and Technology. [*NIST Digital Library of Mathematical Functions, Gamma Function*](https://dlmf.nist.gov/5.11).
11. R. B. Paris. *The asymptotics of the Touchard polynomials*. Mathematica Aeterna, 6(5):765–779, 2016. [arXiv:1606.07883v1](https://arxiv.org/abs/1606.07883v1)
