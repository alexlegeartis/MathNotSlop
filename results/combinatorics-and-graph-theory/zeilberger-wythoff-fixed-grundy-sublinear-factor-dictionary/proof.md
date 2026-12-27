> Zeilberger's optional challenges 2 and 3 of 30 April 2012 ask for the faster analogous characterization of the positions with Grundy values $2$ and $3$, respectively, after the familiar golden-ratio formula for zero values. The listed offers were \$30 and \$35, with no stated deadline until claimed.
>
> [Original question](https://sites.math.rutgers.edu/~zeilberg/math640_12.html)

# Statement and prior geometry

Let $G(x,y)$ be the Sprague--Grundy value of the game with moves reducing either coordinate or both by the same positive amount. For each $h$ enumerate unordered $h$-positions as $(a_n^h,b_n^h)$, $a_n^h\le b_n^h$, in strictly increasing order of $a_n^h$, starting at $n=0$. Write $d_n^h=b_n^h-a_n^h$ and $\phi=(1+\sqrt5)/2$.

::: theorem
**Theorem 1**. *For each fixed integer $g\ge0$, there is an explicit $\varepsilon_g>0$ and a deterministic exact algorithm that computes a compressed representation of all forward $h$-positions with $a<N$, $0\le h\le g$, in $$O_g((N+1)^{1-\varepsilon_g}\log(N+2))$$ arithmetic operations, including setup. From it one can determine $G(x,y)=g$, the $n$-th forward $g$-position, or its unique position on a specified absolute diagonal, with the same bound in the relevant coordinate or index magnitude. The storage in machine words is sublinear. No bound uniform in a growing $g$ is asserted.*
:::

The input integers occupy $O(\log(N+2))$ bits for the prefix problem; polynomial logarithmic bit-cost factors can be absorbed into a smaller positive exponent. We do not output all $N$ rows separately.

We use the exact sparse row algorithm of Blass--Fraenkel (Blass and Fraenkel 1990) and Nivasch (Nivasch 2009), including Nivasch's Lemmas 2.1--2.2, Theorem 2.15 and finite-state row description FSW. Each row, column and absolute diagonal has exactly one $h$-position in the appropriate orientation; the sets $A_h=\{a_i^h\}$ and $B_h=\{b_i^h\}$ have union $\mathbb N_0$ and exactly one common element. The main-diagonal $h$-position occurs at $a\le2h$. Moreover $d_i^h$ is a permutation of $\mathbb N_0$ and $$-16h\le d_i^h-i\le2h.
\tag{1}$$ Nivasch also proves bounded deviations from the zero positions. His logarithmic algorithm relies on Conjecture 3.10, convergence from a dummy starting state. We instead preserve the exact state and compress repeated local words.

For explicit uniform constants, set $$D=16g,\qquad C=2D+10,\qquad E=C+D,\qquad K=E+2.$$ We give a short direct bound $|a_n^h-\phi n|\le C$ from (1). Suppress $h$. Induct on $n$, starting with $a_0=0$. By induction $|b_j-\phi^2 j|\le C+D$ for $j<n$. The number $M$ of $b_j<a_n$ involves only $j<n$, and complementarity gives $a_n=n+M-e$, $e=0$ or $1$. Hence $$\min\{n,(a_n-C-D)/\phi^2\}\le M
 \le (a_n+C+D)/\phi^2+1.$$ The right inequality implies $a_n\le \phi n+(C+D)/\phi+\phi$. If the minimum on the left is $n$, then $a_n\ge2n-1$; otherwise $a_n\ge\phi n-(C+D)/\phi-\phi$. Since $1/\phi<5/8$, $\phi<13/8$, the error lies below $C$. In particular $$|b_n^h-\phi a_n^h|=|d_n^h-a_n^h/\phi|\le E .
\tag{2}$$

# Exact normalized row state

Put $I(r)=\lceil r/\phi\rceil=\#\{i:a_i^0<r\}$. For each $h$, let $n_h$ count earlier forward rows, $F_h$ be the smallest unoccupied nonnegative diagonal, and store $$\begin{aligned}
 f_h&=F_h-I(r),\\
 U_h&=\{d_i^h-I(r):i<n_h,\ d_i^h-I(r)>f_h\},\\
 V_h&=\{b_i^h-r-I(r):i<n_h,\ b_i^h-r-I(r)\ge f_h\}.
 \end{aligned}$$ We have $|n_h-I(r)|\le C+1$, $n_h-D\le F_h\le n_h$, and earlier $d_i^h\le n_h-1+D$. Since $b_i^h-r<d_i^h$ for $a_i^h<r$, every state entry lies in $[-K,K]$. Hence the number of possible states is at most $$S=(2K+1)^{g+1}2^{2(2K+1)(g+1)}.
\tag{3}$$ An input on row $r$ specifies which labels $h$ have no earlier reflected point at column $r$ (that is, $a_i^h<r=b_i^h$). For each such $h$ in increasing order choose the smallest integer $\delta_h\ge f_h$ not in $U_h,V_h$ or the offsets already chosen at lower labels on this row. Its pair is $$(r,r+I(r)+\delta_h).
\tag{4}$$ For no placement record $\delta_h=\bot$. Insert chosen offsets into their masks, advance each first-free diagonal through occupied entries, decrease column offsets by $1$ for the next physical row, delete entries below the new first-free diagonals, and subtract $1$ from all state offsets precisely when $h=0$ was inserted. This last operation accounts for the change in $I(r)$. This is Nivasch's exact FSW transition; $h=0$ when present has $\delta_0=0$. Start at row zero with first-free offsets $0$ and empty masks. For the direct scan, a point on the main diagonal is not marked as an *earlier* reflection, whereas an off-diagonal forward point supplies a reflection flag in its future row. Correctness is that of the sparse row algorithm, derived from the truncated mex recurrence in Nivasch's Lemma 1.3. As explained by (1)--(2), neither state entries nor actual output offsets exceed $K$ in magnitude. All steps are constant work for fixed $g$.

Let $W_g(r)=(\delta_0,\ldots,\delta_g)$ be the output word over the finite alphabet $([-K,K]\cap\mathbb Z\cup\{\bot\})^{g+1}$ and let $P(m)$ count its distinct factors of length $m$.

# One shorter factor suffices

::: lemma
**Lemma 1**. *There exists an explicit $\kappa_g$ with $P(m)=O_g((m+1)^{\kappa_g})$.*
:::

::: proof
*Proof.* Put $J=E+2$, $T_0=2(J+2g+2)$, and let $$\ell(m)=\lceil m/\phi\rceil+2J+3,\qquad
 \Theta=\{-2J-4,\ldots,2J+4\}.$$ For an interval $[R,R+m)$, $R\ge T_0$, choose $$p=\lfloor R/\phi\rfloor-J,\quad
 \theta=R-p-I(p).$$ Here $p>2g$. If a forward point has larger coordinate in the target interval, (2) forces its smaller coordinate in $[(R-E)/\phi,(R+m-1+E)/\phi]\subset[p,p+\ell(m))$. Also $\theta\in\Theta$, since $p+I(p)=\phi p+e'$ with $0\le e'<1$. Thus every relevant earlier reflection comes from one factor $v=W_g[p:p+\ell(m)]$; its forward points are off the main diagonal. Let $c_0(i)$ be the number of non-$\bot$ zeroth components at positions $j<i$ in $v$. Then $I(p+i)=I(p)+c_0(i)$. If $v_i(h)=\delta\ne\bot$, it supplies a reflection of label $h$ at target offset $$j=i+c_0(i)+\delta-\theta
\tag{5}$$ whenever $0\le j<m$. Every actual reflection is marked exactly by this procedure. Importantly, (5) depends on the shorter word and the bounded phase only. The target word and terminal state are determined by these flags and one of the $S$ initial states. Accounting for the at most $T_0$ early starts gives $$P(m)\le T_0+S|\Theta|P(\ell(m)).
\tag{6}$$ For $m\ge m_0:=8(2J+4)$, $\ell(m)\le3m/4$. With $B=T_0+S|\Theta|+1$, choose $\kappa_g=4\lceil\log_2 B\rceil$. Iterating (6) for $P(m)+1$ down to the finite alphabet bound at $m<m_0$ proves the claim, as $(4/3)^4>2$. ◻
:::

This is a deterministic statement about all factors of the infinite word. It neither assumes them to be Fibonacci-automatic nor estimates their count from samples.

# The compressed scan

Fix $k\ge m_0$. Pad $N$ to a multiple of $k$ and compute the first up to four blocks directly. Give each distinct length-$k$ word a canonical ID using a symbol trie: store its symbols and counts, and append only its ID to the block list. Keep the actual terminal state. The startup costs $O_g(k)$; during direct scanning $I(r)$ is updated by the zero-placement flag.

For every succeeding block starting at $R\ge4k$, its antecedent $[p,p+\ell(k))$ from the lemma lies entirely earlier: $$p+\ell(k)\le (R+k)/\phi+J+4\le R.$$ Because $\ell(k)<k$, it spans at most two stored blocks. Use two deterministic caches:

1.  Index a slice by the ID of its first block, the adjacent second ID (or sentinel), and its starting offset in the first block. On a miss copy the shorter factor and intern it by exact symbol equality. On a hit retrieve its canonical ID.

2.  Index a transformation by the shorter factor ID, phase $\theta$, and the actual start state. On a miss compute the flags by (5), run the exact row transition for $k$ rows, and intern its output word, terminal state and per-label counts. On a hit reuse all those outputs.

Append the output block ID, propagate the terminal state, and proceed. By induction the shorter word is actual; (5) reconstructs all and only actual incoming flags; hence the next word and state are exact. Reuse depends on full exact key equality, not resemblance or a signature learned from observations. A partial final block may safely be padded.

There are at most $N/k+1$ blocks. In the first cache, every pair of adjacent block IDs corresponds to an *actual* length-$2k$ factor, so the number of possible keys is at most $k(P(2k)+P(k))=O_g(k^{\kappa_g+1})$. Each first miss costs $O_g(k)$ for copying and interning. The number of second-cache misses is at most $S|\Theta|P(\ell(k))=O_g(k^{\kappa_g})$, each also $O_g(k)$. Use exact tries over the finite alphabet and balanced comparison trees for constant-size keys. Each block needs $O_g(\log(N+2))$ search and arithmetic work aside from the first-time long-word costs. For instance $$\lfloor r/\phi\rfloor =
 \left\lfloor \frac{\operatorname{isqrt}(5r^2)-r}{2}\right\rfloor$$ where $\operatorname{isqrt}$ is the integer square root (and $I(r)=\lfloor r/\phi\rfloor+\mathbf 1_{r>0}$). Bisection costs $O(\log(N+2))$ integer operations, with no floating-point comparison. The complete time is $$O_g\big(k+(N/k+1)\log(N+2)+k^{\kappa_g+2}\big).
\tag{7}$$ Word storage is $O_g(N/k+1+k^{\kappa_g+1})$. Choose $k=\max(m_0,\lfloor N^{1/(\kappa_g+3)}\rfloor)$, using the direct scan for small $N\le k$. Then (7) gives the theorem with $\varepsilon_g=1/(\kappa_g+3)$. In particular $g=3$ has $D=48,C=106,K=156$; $\kappa_3=10300$ is a conservative valid choice, hence $\varepsilon_3=1/10303$. This weak explicit exponent proves an unconditional polynomial improvement; it is not a measured practical speedup. Any permissible choice of $k$ is exact, and the lazy scan avoids building the huge theoretical state space.

For the $n$-th forward pair choose $N=2n+C+1>a_n^g$, count the $g$-occurrences in blocks and select the required occurrence in its stored word, evaluating (4). For $x\le y$, membership of $G(x,y)=g$ is precisely the presence of the symbol $\delta_g$ in row $x$ with $y=x+I(x)+\delta_g$. For prescribed absolute diagonal $d$, (1) and the coordinate bound confine the smaller endpoint to $|a-\phi d|\le C+2D$; inspect this constant-sized interval after scanning a compressed prefix up to $2d+C+2D+1$. A reflected row query similarly uses (2) to inspect a bounded interval around $b/\phi$. This proves all assertions for every nonnegative input, including the origin.

# Related Work

[Vincent Zhu](https://github.com/vzhu08/math-results/blob/b682b2cd11581fbffe1eb2231ad304099668a8a7/results/wythoff-value-two/paper.tex) independently posted a 6,711-state Fibonacci rule for Grundy value two on 26 December 2026 at 07:05 UTC, before this note. It gives logarithmic arithmetic complexity for that value. Our uniform fixed-cutoff theorem is an alternative, weaker complexity bound for value two; the contribution addressing the third challenge is the unconditional sublinear bound for value three. We make no priority or prize claim for value two.

Nivasch's bounded offsets and reflection contraction are prior; his logarithmic algorithm assumes convergence. We instead retain the true state and exploit repeated local factors. Friedman--Landsberg (Friedman and Landsberg 2009) study strip geometry; Landman (Landman 2002) establishes fixed-coordinate periodicity. Neither gives the factor-complexity or sublinear theorem. The fixed-cutoff bounds share one mechanism.

Exact diagnostics compare four compressed scans with a $44\times44$ direct mex board. The algorithmic bound uses exact tries and comparison trees and makes no assumption on hash-table performance. No benchmark or payout is claimed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the contraction lemma, exact algorithm, proof and reference implementation.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review checked the source, state and contraction bounds, cache analysis and query extraction. No human peer review or Lean formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-blassfraenkel1990 .csl-entry}
Blass, Uri, and Aviezri S. Fraenkel. 1990. "The Sprague--Grundy Function for Wythoff's Game." *Theoretical Computer Science* 75 (3): 311--33. <https://doi.org/10.1016/0304-3975(90)90098-3>.
:::

::: {#ref-friedmanlandsberg2009 .csl-entry}
Friedman, Eric J., and Adam S. Landsberg. 2009. "On the Geometry of Combinatorial Games: A Renormalization Approach." In *Games of No Chance 3*, edited by Michael H. Albert and Richard J. Nowakowski, 56:349--76. MSRI Publications. Cambridge University Press. <https://library.slmath.org/books/Book56/files/42friedman.pdf>.
:::

::: {#ref-landman2002 .csl-entry}
Landman, Howard A. 2002. "A Simple FSM-Based Proof of the Additive Periodicity of the Sprague--Grundy Function of Wythoff's Game." In *More Games of No Chance*, edited by Richard J. Nowakowski, 42:383--86. MSRI Publications. Cambridge University Press. <https://library.slmath.org/books/Book42/files/landman.pdf>.
:::

::: {#ref-nivasch2009 .csl-entry}
Nivasch, Gabriel. 2009. "More on the Sprague--Grundy Function for Wythoff's Game." In *Games of No Chance 3*, edited by Michael H. Albert and Richard J. Nowakowski, 56:377--410. MSRI Publications. Cambridge University Press. <https://doi.org/10.1017/CBO9780511807251.019>.
:::
:::
