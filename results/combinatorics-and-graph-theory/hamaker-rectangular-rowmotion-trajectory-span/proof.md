::: slopquestion
Hamaker's question in the 2015 AIM workshop notes (Section 2.8, p. 6) asks: for $P=p\times q$, can constant coefficients satisfy $(\operatorname{Row}^{PL})^k(v)=\sum_jc_j X_{\operatorname{Row}^k(I_j)}$ for every $k\ge0$?
:::

# Setup and known identities

The question is recorded in [@hamaker2015aim Section 2.8]. Put $P=[a]\times[b]$, $a,b\ge1$, $N=a+b$. Use decreasing ideal indicators, boundary labels $1$ below and $0$ above. The piecewise-linear toggle at a cell replaces its label by the minimum over lower covers plus the maximum over upper covers minus its old label; a missing real-cover set is replaced by the appropriate boundary singleton. Rowmotion $R$ toggles top to bottom.

Grinberg--Roby's birational reciprocity theorem [@grinbergroby2015 Theorem 32] gives the identity $$(R^{i+j-1}x)(i,j)=1-x(a+1-i,b+1-j).$$ It applies to all real labelings, not only those in the order polytope: substitute the positive birational labels $\exp(-x_u/\epsilon)$, including the prescribed boundary labels, in the arbitrary-boundary reciprocity identity and take $-\epsilon\log$ as $\epsilon\downarrow0$. Finite subtraction-free compositions tropicalize to the stated toggle. Applying reciprocity twice gives $R^N=1$.

Write $r_t=R^t x$, with indices modulo $N$, and recombine via $$p_t(i,j)=r_{t+i-1}(i,j).$$ File $s=i+b-j$ lies between $1$ and $N-1$. Promotion $\Pi$ toggles files in increasing order. The earlier-file lower neighbor $(i-1,j)$ and upper neighbor $(i,j+1)$ are at promotion time $t+1$; the later-file lower and upper neighbors $(i,j-1)$ and $(i+1,j)$ are still at $t$. Recombination puts the two lower neighbors at row time $t+i-1$ and the upper ones at $t+i$, exactly the row update. Thus $p_{t+1}=\Pi p_t$ and conversely $r_t(i,j)=p_{t+1-i}(i,j)$. These shifts also preserve ideal trajectories: for lower neighbors at different times, the required inequality holds in the intermediate ideal, after the upper-cell row toggle and before the lower-cell row toggle, or after the lower-cell promotion toggle and before the upper-cell promotion toggle in the reverse direction. Equal-time neighboring labels satisfy the usual ideal inequality. This is the recombination mechanism of [@einsteinpropp2014], written in the present orientation.

Define $$L_s=\max(0,s-b),\quad U_s=\min(a,s),\quad h_s=U_s-L_s,\qquad
 H_s=L_s+\sum_{i=L_s+1}^{U_s}x_{i,i+b-s}.$$ In particular $H_0=0$ and $H_N=a$. A file toggle replaces $H_s$ by $H_{s-1}+H_{s+1}-H_s$. Indeed the minimum term at one cell and maximum term at its preceding cell in the file use the same two labels, and together count those labels once. The extreme minimum and maximum contribute the sole remaining neighbor if present, or boundary $1$ at $s=b$ and boundary $0$ at the top. All adjacent-file labels are counted once. Since $L_{s-1}+L_{s+1}-2L_s=\mathbf1_{s=b}$, the adjusted sums obey the asserted rule, also for singleton files. Consequently differences $d_s=H_s-H_{s-1}$ rotate one position left under promotion, as in [@einsteinpropp2014]. Their total is $a$.

Reciprocity also gives $$p_t(i,j)+p_{t+s}(a+1-i,b+1-j)=1.$$ Indeed the second row label in reciprocity is at row time $t-j$, corresponding to promotion time $t+s-N$.

# Exact affine hull

Let $I=(t,t+s]$ be a nonempty proper cyclic interval in $[N]$, and denote its time-file coordinates by $z_{I,i}$ for $L_s<i\le U_s$. An ordinary ideal is encoded by a boundary path from $(0,b)$ to $(a,0)$ with $a$ east steps. Its support $A$ is the $a$-subset of east-step indices; the ideal label on file $s$ at index $i$ is $1_{\{|A\cap[s]|\ge i\}}$. The differences $d_s$ are exactly the binary support word. Rotation of these differences therefore identifies the full ordinary promotion trajectory with the interval-threshold array $$z_{I,i}(A)=\mathbf1_{\{|A\cap I|\ge i\}}.$$

Let $W$ be the affine space given by $$z_{I,i}+z_{I^c,a+1-i}=1,\qquad
 L_s+\sum_i z_{I,i}=\sum_{k\in I}u_k,\qquad
 \sum_{k=1}^N u_k=a,$$ where $u_k=z_{\{k\},1}$. The identities above put every real promotion trajectory in $W$. Choose one representative per complementary interval pair, using the shorter interval except arbitrary choices in ties; call the set $\mathcal J$. For $N>2$ every singleton is retained. Complementary coordinates are determined bijectively and their sum equations are redundant. Hence $$D=\dim W=N-1+\sum_{I\in\mathcal J}(h_{|I|}-1).$$ For $N=2$ the two singleton values are complementary and $D=1$; the same formula holds.

We prove that the ordinary arrays affinely span $W$. Consider the functions on the $a$-subset slice consisting of $1$, any $N-1$ singleton indicators, and $$\binom{|A\cap I|}{d}\quad(I\in\mathcal J,\quad 2\le d\le h_{|I|}).$$ These $D+1$ functions are affine combinations of threshold coordinates, because a function $f$ on integers $L,\dots,U$ obeys $$f(z)=f(L)+\sum_{i=L+1}^U(f(i)-f(i-1))\mathbf1_{z\ge i}.$$ Suppose there is a nonzero linear relation and choose a highest-degree term $d\ge2$ belonging to interval $I$. Choose $d$ disjoint inside--outside pairs, including the two adjacent pairs at the two boundary edges of $I$, which are disjoint because each side has at least $d$ elements. The remaining $d-2$ pairs are arbitrary. Fix $a-d$ elements outside their $2d$ endpoints; this is feasible because $d\le a,b$. Alternately sum the relation over the $2^d$ choices of one endpoint per pair, so every evaluation is on an $a$-subset. Lower-degree terms vanish. For an interval $J$, the alternating sum of its degree-$d$ moment is $$\prod_{(x,y)}(\mathbf1_{x\in J}-\mathbf1_{y\in J}),$$ by expanding the binomial as a sum over $d$ distinct elements. A nonzero product requires separation of both adjacent boundary pairs, forcing the two boundary edges of $J$ to be exactly those of $I$. Thus $J=I$ or $I^c$, and only $I$ was retained. Its product is nonzero, a contradiction. Once all degrees $d\ge2$ are removed, the only relation among all singleton indicators and the constant is the prescribed total: exchanges of included and excluded elements force every singleton coefficient equal. Thus the listed functions are independent. This proves $\dim\operatorname{aff}\{z(A)\}\ge D$, hence equality with $W$.

Every real trajectory recombines into $W$, so it is an affine combination of at most $D+1$ ordinary trajectories. The inverse time-coordinate permutation gives the desired simultaneous identity for rowmotion at all times. Coefficients sum to one; no positivity is asserted.

# Spectral companion

The dynamical span of the piecewise-linear evaluation functions restricts isomorphically to its discrete counterpart: a relation vanishing on all ideal arrays vanishes on their affine hull, hence all real trajectories. The constant lies in the span by reciprocity. The statement also applies when the continuous domain is the order polytope. The time shift commutes with restriction.

Put $m=\min(a,b)$. Filter the interval-moment basis by degree. At degree at most one the $N$ singleton functions form a regular cyclic representation. In each associated quotient of degree $d\ge2$, each length $d\le s<N/2$ gives another $N$-cycle. For even $N$ the middle length has $N/2$ complementary pairs; cycling through $N/2$ positions replaces a count $z$ by $a-z$, and $$\binom{a-z}{d}=(-1)^d\binom zd+\text{lower-degree terms}.$$ Thus the middle family gives one twisted cycle with the sign $(-1)^d$. Since the operator has finite order, multiplicities add in this invariant filtration. For $\zeta^N=1$, the exact multiplicity is $$1+\sum_{d=2}^{m}\left[
\max\{0,\lfloor(N-1)/2\rfloor-d+1\}
+\mathbf1_{\{N\ {\rm even},\,\zeta^{N/2}=(-1)^d\}}\right].$$ The dimension is $D+1$. For $a=b=2$ this gives multiplicities $2,2,1,1$ at $1,-1,i,-i$, agreeing with Propp's explicit six-dimensional example [@propp2021 Section 5]. Propp's example is a prior special case; our spectral calculation is a companion, not a second original question.

# Scope and priority

The known reciprocity, recombination and rotating file differences are credited above. The added argument is completeness of the affine relations by mixed differences on the fixed-cardinality slice, resolving the simultaneous trajectory question. Targeted searches of the recent literature, MathNotSlop catalogue and external open-problem/proof archives found no matching general result; this is not an absolute priority guarantee. There is no claim for arbitrary posets or birational evaluation functions, and no prize claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the interval-moment independence proof, checked conventions and sources, and prepared this note. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot root reviewer independently passed the primary-source and mathematical audit, including recombination, boundaries, mixed differences, and spectral quotient. No human or Lean verification is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
