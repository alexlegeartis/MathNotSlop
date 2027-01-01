# The crossover exponent of the Domany–Kinzel critical curve (1988)

Note 570. First published 22 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that $p_c(q)-1/2$ is bounded above and below by positive multiples of $\sqrt{1-q}$ as $q\uparrow1$, answering the crossover-exponent question attributed to Durrett (1988). The upper bound is Liggett's. We obtain the lower bound by a finite discrete population contraction. A quadratic supersolution for a truncated walk lifetime controls both the gap of extremal paths and the width of the backward ancestral interval.

Konno [2, Open Problem 7.1.2, p. 104] attributes to Durrett [1, p. 98] the question of the exponent $\theta\in[0,1]$ such that $p_c(q)-1/2$ lies between positive multiples of $(1-q)^\theta$ as $q\uparrow1$. The question appears on Konno's [printed p. 104](https://da.lib.kobe-u.ac.jp/da/kernel/81001053/81001053.pdf#page=110); Durrett's original text was not independently retrieved.
In the source model [2, § 7.1, p. 103], site updates are conditionally independent: the occupation probability is $0,p,q$ when zero, one or two nearest parents are occupied, with $0\le p\le q\le1$. Write $\rho(p,q)$ for survival probability from $\{0\}$, equal to the source's density by its lemma on p. 104. Define $p_c(q)=\inf\{p\in[0,q]:\rho(p,q)>0\}$.

Liggett's estimate [3], stated in Konno's Theorems 7.1.1 and 7.4.1, gives the square-root upper bound; in particular, the second inequality of [Theorem 7.4.1, p. 110](https://da.lib.kobe-u.ac.jp/da/kernel/81001053/81001053.pdf#page=116) is

$$
 \rho(p,q)\ge\frac{2p-q+\sqrt{q(q-4p(1-p))}}{2p^2}
 \qquad(p\ge1/2,\ q\ge4p(1-p),\ p\le q).
$$

For $p_*=(1+\sqrt{1-q})/2$ and $3/4\le q<1$, $p_*\le q$, $4p_*(1-p_*)=q$ and $2p_*-q=\sqrt{1-q}+1-q>0$. Thus the survival set is nonempty and $p_c(q)\le p_*$.

**Theorem 1.** For $0<\sqrt{1-q}\le1/80000$,

$$
 \frac{\sqrt{1-q}}{160000}\le p_c(q)-\frac12\le\frac{\sqrt{1-q}}2.
$$

Thus $\theta=1/2$. The constants are convenient rather than optimized.

**Proof.** *Arrow graph and two walks.*
On the even space-time lattice use integer labels $x$ at physical positions $2x+t$ in the source process at time $t$. A site of label $x$ at time $t+1$ has parent labels $x,x+1$ at time $t$, since their physical positions differ from its own by $-1,+1$. Assign its possible arrows from itself to these parents. The occupied set at time $t+1$ comprises sites with an arrow to an occupied parent.

For the estimates, instead read each such arrow as outgoing along an auxiliary layer order: from $x$ to $x$ or $x+1$ on the next layer. In this direction the usual spatial coordinate is $2x-t$, with $t$ now the auxiliary layer index. The two directions are related by reversing the order of the independent rows of a finite slab. We bound outgoing descendant counts first and transfer them to the source process below.

Write $\varepsilon=1-q$. Independently at each site, draw an envelope arrow: both arrows with probability $d$ and each single arrow with probability $(1-d)/2$. Independently erase all arrows at the site with probability $\varepsilon$. The resulting law has probabilities $\varepsilon$ for no arrow, $qd$ for both, and $q(1-d)/2$ for each single arrow. Thus, for the original incoming-parent update, exactly one occupied parent leads to probability $p=q(1+d)/2$, and two to probability $q$. For the source direction these updates are conditionally independent because the new row is independent of the past and draws at distinct sites are independent.

Let $a=(1+d)/2$. The outer paths of the envelope always take the leftmost/rightmost available arrow. They bound every envelope or erased-graph descendant, since on the staggered integer line two paths cannot cross without meeting. From two starting sites with gap $j\ge0$, the gap between these outer paths increases, decreases or stays, while positive, with probabilities

$$
 u=a^2,\quad v=(1-a)^2,\quad w=2a(1-a).
$$

At gap zero, it increases to one with probability $d$, otherwise remains zero.

For a start at a single site, whenever the two outer paths coincide, every surviving path must pass the common site. Thus survival to time $t$ implies survival of the *contact chain*: it has the gap transitions above, but at gap zero it is killed before taking its step with probability $\varepsilon$. Killing at positive gaps is ignored, making this an upper estimate. Let $C_t(j)$ be its survival probability from gap $j$. It decreases in $t$, and $C_0(j)=1$.

The same positive-state walk arises in the opposite direction, with absorption at zero. For a target interval $[l,r]$ of width $j=r-l+1>0$, its predecessors in the envelope are a contiguous interval: the $j-1$ interior predecessor sites $l,\ldots,r-1$ certainly enter, while the distinct sites $l-1,r$ enter independently with probability $a$. Hence its new width is $j-1+\operatorname{Bin}(2,a)$, even for $j=1$. Empty ancestry is absorbing. Let $D_t(j)$ be the probability of nonempty ancestry from width $j$. The independence of different levels and invariance under reversal of the order of any finite collection of levels justify using the same width law for a target traced backward. Again $D_t(j)$ decreases in $t$, $D_t(0)=0$, and $D_0(j)=1$ for $j>0$.

*A common lifetime supersolution.*

Choose an integer $H\ge1$, put $N=16H$, $d=1/N$, and $T=N^2=256H^2$. For either survival function $R=C,D$, let

$$
 F_t^R(j)=\sum_{s=0}^{t-1}R_s(j).
$$

This is the expected truncated lifetime, between $0$ and $t$, including the initial alive step. In the interior $j>0$ the first-step recursion is

$$
 F_{t+1}^R(j)=1+uF_t^R(j+1)+vF_t^R(j-1)+wF_t^R(j).
$$

For $D$ the boundary $F_t^D(0)=0$. For $C$,

$$
 F_{t+1}^C(0)=1+(1-\varepsilon)[(1-d)F_t^C(0)+dF_t^C(1)].
$$

These recursions refer to the first row and then an independent remaining slab; translation invariance permits restarting at the new gap/width.

Set $B=256$ and $G_c(j)=c+Bj(2H-j)$ for $0\le j\le H$. The positive-state expected change of the quadratic term is

$$
\begin{aligned}
 &u[(j+1)(2H-j-1)-j(2H-j)] +v[(j-1)(2H-j+1)-j(2H-j)]\\
 &\qquad=2d(H-j)-(u+v)\le-\tfrac14,
\end{aligned}
$$

because $u-v=d$, $u+v\ge1/2$, and $8dH\le1$. Therefore the interior recursion maps functions bounded by $G_c$ back below $G_c$, since $B\ge4$. At $j=H$ the bound follows from $F_t^R(H)\le t\le T=BH^2$, needing no assumption on states beyond $H$. At zero use $c=0$ for $D$. For $C$ take $c=(1+2dBH)/\varepsilon=33/\varepsilon$; the boundary recursion is at most $1+(1-\varepsilon)(c+2dBH)\le c$. Induction in $t$ now gives $F_t^R(j)\le G_c(j)$ for $t\le T,\,j\le H$.

Since $T R_T(j)\le F_T^R(j)$, we obtain

$$
 C_T(0)\le \frac{33}{\varepsilon N^2},\qquad
 D_T(1)\le \frac{32}{N},\qquad
 \sum_{s<T}D_s(1)\le 32N. \tag{1}
$$

This single argument replaces the separate gambler's-ruin, reflection, geometric-sojourn and return-time estimates.

*Expected envelope population of an interval.*

Let $W_t(j)$ denote the expected number of outgoing envelope descendants of $[0,j-1]$ after $t$ steps, for $j\ge1$. All sums are finite by unit-speed propagation. Enlarging $[0,j-1]$ by its next point $j$ gains a target if and only if the target's nonempty backward interval has left endpoint exactly $j$. After translating each target to zero, summing over targets counts exactly one left endpoint when the backward interval is nonempty. Consequently

$$
 W_t(j+1)-W_t(j)=D_t(1). \tag{2}
$$

Equivalently, if its backward interval relative to the target is $[l,r]$, the targets whose ancestors intersect an interval $[a,b]$ are exactly the translates $y\in[a-r,b-l]$; their number is $(b-a)+(r-l+1)$.

In the first row a single start gives one child with probability $1-d$ or two adjacent children with probability $d$. As the subsequent slab is independent,

$$
 W_{t+1}(1)=(1-d)W_t(1)+dW_t(2)=W_t(1)+dD_t(1).
$$

Using $W_0(1)=1$ and (1), we obtain $W_T(1)\le 33$. In particular the expected envelope population from an interval of width $g+1$ after $T$ steps is

$$
 W_T(g+1)=W_T(1)+gD_T(1)\le33+32g/N. \tag{3}
$$

*Contracting the expected population.*

Let $g$ be the gap between envelope outer paths from one site after $T$ steps; let $I$ be the indicator that the erased graph has a descendant at that time. The envelope gap walk (without contact killing) has expected increment $d$ at every state and squared increment expectation at most $1$. Conditional on current gap $j$, the new second moment is at most $j^2+2dj+1$. Consequently

$$
 \mathbb{E}g^2\le d^2T^2+T=2N^2,
 \qquad \mathbb{E}I\le C_T(0).
$$

For example, the same bound follows by induction from the first-step recursion, with supersolution $(j+dt)^2+t$.

When $I=1$, the erased descendants at the midpoint lie inside the full envelope interval of width $g+1$; if $I=0$, they remain empty. On the independent second slab, even retaining all arrows, (3) bounds the conditional expected population by $I(33+32g/N)$. If $X_{2T}$ counts actual erased-graph descendants at time $2T$, then

$$
 \begin{split}
 \mathbb E X_{2T}&\le \mathbb E[I(33+32g/N)]\\
 &\le \mathbb E[(g/N)^2/8+2081I]\\
 &\le \tfrac14+2081\cdot\frac{33}{\varepsilon N^2}.
 \end{split}
$$

The middle bound is immediate from $(g/N-128)^2\ge0$ on survival, and from nonnegativity off survival. Thus $\mathbb E X_{2T}<1/2$ whenever $\varepsilon N^2\ge10^8$.

In the outgoing erased graph, the expected descendant count is submultiplicative in time: condition on the current finite set, use the union bound for each target, and sum over targets; by independence of later slabs and translation invariance, the expected number of descendants from every current site is the single-start mean. Hence the expected count at multiples of $2T$ is at most $2^{-m}$. For the original incoming-parent process, reverse the order of the slab rows: the event that $y$ is a descendant of the seed in the original process becomes the event that $0$ is an outgoing descendant from $y$. Translation invariance changes the latter to the outgoing event from $0$ to $-y$. Summing over the finite possible endpoints therefore bounds the original survival probability at the same time by the outgoing expected count. This proves extinction of the original process, without presuming a self-duality of the one-seed law.

*The critical window.*

For $0<\sqrt\varepsilon\le1/80000$, take $H=\lceil 10000/(16\sqrt\varepsilon)\rceil$, so $10000\le N\sqrt\varepsilon\le20000$. Then $\varepsilon N^2\ge10^8$, and the previous argument gives extinction at $p=(1-\varepsilon)(1+1/N)/2$. Because $1-\varepsilon\ge1/2$, we have

$$
 p-\tfrac12=\tfrac12((1-\varepsilon)/N-\varepsilon)
 \ge \frac{\sqrt\varepsilon}{160000}.
$$

The source process is attractive and monotone in $p$ for fixed $q$: use the same sitewise uniforms for both updates, whose thresholds are nondecreasing both in parent count and in $p$. Hence extinction at this parameter implies extinction for every smaller $p$, so $p_c(q)\ge p$. Combining the inequality with Liggett's upper bound proves the theorem.

$\square$

## Related work and scope
The killed branching–coalescing arrow graph and first-moment extinction arguments have close antecedents. Mohylevskyy, Newman and Ravishankar [5, § 2, p. 488, and pp. 489–490] use double-arrow and death probabilities $\delta(1-\varepsilon')$ and $\delta\varepsilon'$, with each single-arrow probability $(1-\delta)/2$. Our four arrow probabilities have this form for $\delta=\varepsilon+qd$ and $\varepsilon'=\varepsilon/\delta$. They explicitly distinguish arrow time from voter-process time (p. 489). Their offspring-mean bound gives extinction when death exceeds the double-arrow probability, a linear rather than quadratic scale in small branching.

Newman, Ravishankar and Schertzer [6, § 3.5, arXiv v1, p. 25] prove large-killing continuum extinction by a first-moment argument. Their Lemma 4.1 and Corollary 4.1 (arXiv v1, pp. 29–30, citing Sun and Swart) give discrete return-tail and full-layer occupation scales. Our proof gives direct uniform finite-lattice estimates via the quadratic lifetime bound and expected interval population, without a continuum limit; continuum nonpercolation alone does not imply the needed uniform lattice extinction. Lübeck [4] numerically confirmed the reciprocal crossover exponent $\phi=2$. We prove a two-sided order bound, not a limiting constant, and make no claim at $q=1$ or in the nonattractive regime.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0647e789c339547dff65639b8d832417956fc294/results/probability-and-statistics/durrett-domany-kinzel-crossover/lean) constructs the actual independent arrow law and finite graph processes, proves the contact and width recursions, quadratic supersolution, exact population identity, gap moment, contraction and extinction. It derives the finite transition kernel of the source update (the product of the occupation and nonoccupation probabilities at possible new sites, zero for impossible sets). A countable-state summation argument transfers the time marginals, not an assumed equality of survival laws. This suffices for extinction since survival forever implies nonemptiness at every time. The source path probabilities have the given initial seed and transition kernel; its conditional-history law implies the two-time transition equations used in Lean. The only external comparison inputs are monotonicity in $p$ for the actual attractive source process (the common-uniform coupling above), and the Holley–Liggett survival inequality quoted by Konno in Theorem 7.4.1. The source upper bound and nonemptiness follow from that inequality. All 31 modules were independently replayed. Of the 33 Main axiom reports, 31 contain only the standard Lean axioms and two depend on no axioms; the two established comparison facts are typed premises.

## AI Usage
OpenAI Dot developed the argument, refined its exposition and formalized it. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked sources, the proof and its formal correspondence, and replayed the Lean modules. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/c60c0f204750eaff15742fa912fbc72aca824d5c/results/probability-and-statistics/durrett-domany-kinzel-crossover/note.pdf) used renewal and excursion-tail estimates and a half-line exponential-moment iteration. We keep the arrow and dual-interval mechanisms, use a quadratic lifetime supersolution and direct expected-population contraction, and add formal verification. The crossover exponent is unchanged.

## References

[1] Richard Durrett. *Lecture Notes on Particle Systems and Percolation*. Wadsworth & Brooks/Cole, 1988. Historical attribution via Konno.

[2] Norio Konno. *Lecture Notes on Interacting Particle Systems*, volume 3 of *Rokko Lectures in Mathematics*. Department of Mathematics, Kobe University, 1997. [doi:10.24546/81001053](https://doi.org/10.24546/81001053)

[3] Thomas M. Liggett. Survival of Discrete Time Growth Models, with Applications to Oriented Percolation. *Annals of Applied Probability*, 5(3):613–636, 1995. [doi:10.1214/aoap/1177004698](https://doi.org/10.1214/aoap/1177004698)

[4] Sven Lübeck. Crossover scaling in the Domany–Kinzel cellular automaton. *Journal of Statistical Mechanics: Theory and Experiment*, P09009, 2006. [doi:10.1088/1742-5468/2006/09/P09009](https://doi.org/10.1088/1742-5468/2006/09/P09009) · [arXiv:cond-mat/0608369v1](https://arxiv.org/abs/cond-mat/0608369v1)

[5] Yuriy Mohylevskyy, Charles M. Newman, and Krishnamurthi Ravishankar. [Ergodicity and Percolation for Variants of One-dimensional Voter Models](https://alea.impa.br/articles/v10/10-19.pdf). *ALEA, Latin American Journal of Probability and Mathematical Statistics*, 10:485–504, 2013.

[6] Charles M. Newman, Krishnamurthi Ravishankar, and Emmanuel Schertzer. Brownian net with killing. *Stochastic Processes and their Applications*, 125(3):1148–1194, 2015. [doi:10.1016/j.spa.2014.09.018](https://doi.org/10.1016/j.spa.2014.09.018) · [arXiv:1309.5651v1](https://arxiv.org/abs/1309.5651v1)
