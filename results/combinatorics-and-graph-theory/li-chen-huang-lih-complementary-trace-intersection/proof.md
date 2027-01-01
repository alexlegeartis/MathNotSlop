# Maximum intersecting families on two complementary trace levels (2013)

Note 1191. First published 24 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove a classification of all maximum intersecting families of $k$-sets on two complementary trace levels, answering Problem 12 of Li, Chen, Huang and Lih (2013). For sufficiently large complements the inside-star result is already their Lemma 13. We treat all complement sizes and show that, in the nontrivial large-complement regime, the maximum families are exactly the stars in the block with larger star size, with both types allowed in a tie. The proof combines two shadow chords with a strict expansion bound.

Li, Chen, Huang and Lih [3, §5, [Problem 12, p. 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p38/pdf/#page=7); arXiv v1, [p. 10](https://arxiv.org/pdf/1304.1861v1#page=10)] ask for all maximum-cardinality intersecting families of $k$-subsets of an $m$-element set that have either $c$ or $d$ elements in a specified $n$-element subset. Their hypotheses are $n<m$, $k\le n<2k-3$, $d<c<k$ and $c+d=n$. Lemma 13 already gives inside stars for sufficiently large $m$, using complementary traces, cross-intersection and products of Kneser graphs. We use these fibres with shadow bounds and a uniform equality argument. Problem 3 is distinct: it requires the family to contain every $k$-subset of a specified set.

Write the two disjoint ground-set blocks as $X,Y$, with $|X|=n$, $|Y|=s=m-n$. Put $a=k-c$, $b=k-d$, $N=\binom nd$, $A=\binom sa$, $B=\binom sb$. Even without $n<2k-3$, the assumptions imply $1\le d<n/2$ and $1\le a<b$. Binomial coefficients are zero when the lower nonnegative integer exceeds the upper nonnegative integer. A star is the family of all available sets containing a fixed point.

**Theorem 1.** Even after dropping the restriction $n<2k-3$, the maximum intersecting families and their cardinalities are as follows.

1. $s<a+b$: the whole available family, of size $N(A+B)$.
2. $s=a+b$: exactly one member of each complementary pair, in an arbitrary choice, of size $NB$.
3. $a+b<s<2b$: the whole level with $d$ elements in $X$, of size $NB$.
4. $s\ge2b$: the stars in the block with larger star size, with both types allowed in a tie. The two sizes are

$$
 M_X=N\bigl((c/n)A+(d/n)B\bigr),\qquad
 M_Y=N\bigl((a/s)A+(b/s)B\bigr).
$$

There are no additional maximizers.

**Proof.** *Fibres and forbidden partners.* Index the fibres by $U\in\binom Xd$. The family is specified uniquely by exterior selections $A_U\subseteq\binom Ya$ for the inside trace $X\setminus U$, and $B_U\subseteq\binom Yb$ for the inside trace $U$. These are exactly the available $k$-sets: the complementary inside trace has size $n-d=c$ and the low trace size $d$; $c+a=d+b=k$. The two types are distinct. Disjointness in the union of blocks is precisely disjointness in each block. Two high traces meet because $2c>n$. A high trace and a low trace can be disjoint only if their indices are equal, since both low traces have the same size $d$. Two low traces that are disjoint require cross-intersecting selections of exterior $b$-sets.

For a family of exterior $b$-sets $F$, define

$$
D_e(F)=\{W\in\binom Ye: W\cap V=\varnothing\text{ for some }V\in F\}.
$$

Equivalently, $D_e(F)$ is the $e$-shadow of the family of complements of members of $F$. For a fixed collection of feasible $B_U$, the largest completion is $A_U=\binom Ya\setminus D_a(B_U)$, since high-trace sets cannot cause other conflicts. Every maximum must be this completion. Its size is

$$
NA+\sum_U g(B_U),\qquad g(F)=|F|-|D_a(F)|.\tag{1}
$$

When $s<a+b$, no high and low exterior sets can be disjoint; since $a<b$ there are no disjoint low exterior sets either. All available sets can be selected. When $s=a+b$ the only forbidden partners are literal complementary sets, since the total ground size is $n+s=2k$. A high exterior $a$-set is disjoint from a low $b$-set precisely when it is its exterior complement in the same fibre; $s<2b$ still excludes low-low exterior conflicts. The complement map interchanges the levels bijectively and all maximum families choose exactly one from every pair.

*The shadow input and binomial inequalities.*

For real $t\ge r$ and integer $r\ge1$ put $P_r(t)=\prod_{i=0}^{r-1}(t-i)/r!$ (and $P_0=1$). The function $P_r$ is positive and strictly increasing on $[r,\infty)$. For $r\le t<u$ and $0\le e<r$,

$$
P_e(u)P_r(t)<P_e(t)P_r(u),\tag{2}
$$

because $P_r/P_e$ is a positive constant times $\prod_{i=e}^{r-1}(t-i)$, which increases strictly. The values for integral $t$ are ordinary binomial coefficients.

We use the Lovász form of Kruskal–Katona, including equality, stated by Keevash [2, p. 1686, first paragraph and Theorem 1; p. 1687, after Theorem 5]: if a nonempty family of $r$-sets has size $P_r(t)$ for real $t\ge r$, its $(r-1)$-shadow has size at least $P_{r-1}(t)$, with equality only if $t$ is integral and the family is the complete $r$-layer on $t$ vertices. Iterating gives the lower bound $P_e(t)$ for the $e$-shadow, $1\le e\le r$. When $e<r$, equality forces equality at every step: at a first strict shadow inequality, the real parameter for that nonempty next layer is strictly larger than $t$ by monotonicity of $P_{r-1}$, and subsequent shadows retain the strict increase. Thus equality for the iterated shadow forces the original family to be complete on a $t$-set. This is the single explicit external input in the formal proof. In all applications below $r=s-b$ or $r=n-d$, with $1\le e\le r$, and any nonempty family has a cardinal parameter $t\in[r,s]$ or $[r,n]$ by continuity, $P_r(r)=1$ and the full-layer count at the upper endpoint.

If $a+b<s<2b$, take $r=s-b$, so $a<r<s/2$. Symmetry and strict increase of binomial coefficients up to the middle imply $A<B$. For a nonempty proper low fibre $F$ let $|F|=P_r(t)$, with $r\le t<s$. Applying Lovász to the complements and then (2) with $u=s$ gives

$$
A|F|<B|D_a(F)|.
$$

Hence $g(F)<B-A$ since $|F|\le B$ and $B-A>0$. The empty fibre also has gain $0<B-A$; the full one has gain $B-A$ since $a+b\le s$ and every $a$-set has a disjoint $b$-set. The exterior $b$-sets intersect pairwise because $s<2b$, so all low fibres can simultaneously be full, and by (1) every maximum must have this form. This proves the third regime.

For the last regime $s\ge2b$, set $r=s-b$, $D=\binom{s-1}{b-1}=P_r(s-1)$, $J_e=\binom{s-1}{e}=P_e(s-1)$ for $1\le e\le r$. We have $0<D<B$ and $A<B$. Define

$$
q(F)=\max\{0,(|F|-D)/(B-D)\},\qquad z(F)=\max\{0,(D-|F|)/D\}.
$$

These are the normalized excess above and deficit below the exterior-star size. They lie in $[0,1]$, have disjoint positive supports, and satisfy $|F|=D+(B-D)q(F)-Dz(F)$.

*Shadow chord.* For $C_e=\binom se$ and $1\le e\le r$,

$$
|D_e(F)|\ge J_e+(C_e-J_e)q(F)-J_ez(F).\tag{3}
$$

For $e<r$, equality can occur only for an empty fibre, a full fibre, or an exterior star.

To prove the chord, write $|F|=P_r(t)$ for a nonempty proper fibre. When $t<s-1$, (2) yields strict inequality above the line from $(0,0)$ to $(D,J_e)$ for $e<r$; when $e=r$ the comparison is equality. For $s-1<t<s$ we need the chord from $(D,J_e)$ to $(B,C_e)$. Here is an elementary finite-product proof of the strict secant comparison used in the formal argument. For $r\le x<y<w$, write $p=y-x$, $h=w-y$, and let $K=P_j$ for $j\ge0$. Define

$$
E_j=K(w)(K(y)-K(x))h-K(x)(K(w)-K(y))p.
$$

The recurrence $P_{j+1}(v)=P_j(v)(v-j)/(j+1)$ gives

$$
\begin{aligned}
(j+1)^2 E_{j+1}&=(x-j)(w-j)E_j\\
&\quad+P_j(y)ph\big(P_j(w)(w-j)-P_j(x)(x-j)\big).
\end{aligned}
$$

For $0\le j<r$ the additional term on the right is strictly positive by the monotonicity of $P_{j+1}$, and $E_0=0$. Thus $E_j>0$ for $1\le j\le r$. Expanding the same recurrence, for $1\le j<r$,

$$
\begin{aligned}
 &(j+1)\bigl[(P_{j+1}(w)-P_{j+1}(y))(P_j(y)-P_j(x))\\
 &\qquad -(P_{j+1}(y)-P_{j+1}(x))(P_j(w)-P_j(y))\bigr]=E_j>0.
\end{aligned}
$$

All positive-degree differences are positive. Comparing successive ratios of upper to lower secants gives, for $1\le e<r$,

$$
(P_r(y)-P_r(x))(P_e(w)-P_e(y))<(P_r(w)-P_r(y))(P_e(y)-P_e(x)).
$$

Taking $x=s-1,y=t,w=s$ gives strict inequality above the second chord. When $e=r$ the comparison is linear. Lovász gives the actual shadow at least $P_e(t)$, proving (3). At $t=s-1$ and $e<r$, equality in (3) forces the complementary family to be the complete $r$-layer on an $(s-1)$-set, so $F$ is exactly the $b$-star at the omitted point. Empty and full fibres give equality directly.

*Expansion of disjoint trace neighborhoods.*

Let $\alpha=\binom{n-1}{d-1}$. If $T\subseteq\binom Xd$ is intersecting, its disjoint neighborhood $\Gamma(T)$ is the family of $d$-sets disjoint from some member of $T$, so $T$ and $\Gamma(T)$ are disjoint. We claim

$$
|T|\le\alpha,\qquad |\Gamma(T)|\ge(N/\alpha-1)|T|,\tag{4}
$$

with strict second inequality for $0<|T|<\alpha$; at $|T|=\alpha$ the family is a star.

The bound and its strictness are also a consequence of Wang and Zhang's neighborhood inequality and the IS-primitivity of Kneser graphs [4, arXiv v1, Corollary 2.4, Proposition 4.1]. We derive them with the same shadow input, including the star equality, rather than invoke another theorem. To see this, let $r'=n-d>d$ and write $|T|=P_{r'}(t)$ if $T$ is nonempty. The neighborhood is the $d$-shadow of its complementary $r'$-sets. Thus $|\Gamma(T)|\ge P_d(t)$. Now $P_{r'}(n-1)=\alpha$ and $P_d(n-1)=N-\alpha$ by binomial symmetry and Pascal's identity. If $t>n-1$, strict monotonicity would give $|T|+|\Gamma(T)|>N$, impossible. If $t<n-1$, use (2) at $u=n-1$ to get strict (4). If $t=n-1$, then $|\Gamma(T)|\le N-\alpha$ because the neighborhood is disjoint from $T$, and Lovász gives the reverse inequality. Equality, with $d<r'$, implies that the complements fill an $(n-1)$-set, i.e. $T$ is an inside star. The empty family satisfies (4) directly.

*Optimization and equality.*

Put $G=B-A>0$ and $H=D-J_a$. Since $a<r$, (3) for $e=a$ implies

$$
g(B_U)\le H+(G-H)q_U-Hz_U,\tag{5}
$$

where $q_U=q(B_U)$, $z_U=z(B_U)$, with equality only at the three fibre types in (3). To control the sum of these inequalities, if $U,V$ are disjoint traces then $B_V$ is disjoint from the forbidden family $D_b(B_U)$ as a family of sets. Pascal gives $J_b=B-D$. If $q_U>0$, then $z_U=0$, so (3) for $e=b$ yields $|B_V|\le D(1-q_U)$. Using the exact formula for $|B_V|$ and $q_V\ge0$, we get $z_V\ge q_U$. In particular two disjoint traces cannot both have positive $q$.

For $t\in[0,1)$ let $T_t=\{U:q_U>t\}$. This is intersecting, and $\Gamma(T_t)\subseteq\{V:z_V>t\}$. Apply (4) to these families and integrate over $t\in[0,1]$; the integral of each indicator $1_{q_U>t}$ is $q_U$, and likewise for $z_U$. With $Q=\sum_Uq_U$, $Z=\sum_Uz_U$ this yields

$$
0\le Q\le\alpha,\quad 0\le Z,\quad Z\ge(N/\alpha-1)Q,\quad Q+Z\le N.\tag{6}
$$

The last inequality is pointwise $q_U+z_U\le1$.

Summing (5), the gain is bounded above by $NH+(G-H)Q-HZ$. If $H\le0$, this is at most $GQ\le\alpha G$, as $Q+Z\le N$. If $H>0$, use (6) to bound the gain by $NH+(G-NH/\alpha)Q\le\max(NH,\alpha G)$. Both endpoint values are realized: an inside star at $i\in X$ takes full $B_U$ exactly in traces containing $i$, and the other $B_U$ empty; the completion consists of precisely all available $k$-sets containing $i$. An exterior star at $j\in Y$ takes the exterior $b$-star in every fibre. Its forbidden $a$-sets are exactly those not containing $j$ (they can be extended to a disjoint $b$-set containing $j$), so its completion takes the corresponding exterior $a$-star. Thus the gain maximum is $\max(NH,\alpha G)$ and maximizers must give equality in every fibre bound (5).

When $NH<\alpha G$, the summed inequality forces $Q=\alpha$. Indeed, for $H\le0$ this follows from $G>0$ and the bound $GQ$; for $H>0$ it follows from the positive slope of $NH+(G-NH/\alpha)Q$. The positive support $T_0$ is intersecting, has size at most $\alpha$, and $q_U\le1$. Therefore $Q=\alpha$ forces $|T_0|=\alpha$, with every positive $q_U=1$. By (4) $T_0$ is a star at some $i\in X$; its $B_U$ are full. Every trace $V$ not containing $i$ has a disjoint trace $U$ in the star: choose a $d$-subset of $X\setminus V$ containing $i$, possible since $n>2d$. If $B_V$ were nonempty, a member would have a disjoint $b$-set in the full $B_U$ because $s\ge2b$, impossible. This is the inside star.

When $\alpha G<NH$, equality forces $Q=Z=0$ because $H>0$ and the summed line has strictly negative slope. Every $B_U$ then has size $D$. Equality in (5) forces an exterior star in each fibre. Distinct centers $i,j\in Y$ would allow disjoint $b$-sets: choose a $b$-set containing $i$ but not $j$, then a $b$-set in its complement containing $j$. Thus centers coincide for disjoint traces. The disjointness graph on $\binom Xd$ is connected: traces differing in one element have union size $d+1$, hence a common disjoint $d$-set since $n>2d$; arbitrary traces are connected by such one-element exchanges. The centers consequently agree, giving one exterior star.

Finally suppose $NH=\alpha G$. Then $H>0$, equality holds in (6)'s expansion inequality, and $Z=(N/\alpha-1)Q$. Fibre equality makes each $q_U$ either $0$ or $1$, so $Q=|T_0|$. If $0<Q<\alpha$, strictness of (4) gives $|\Gamma(T_0)|>(N/\alpha-1)Q$; each such neighbor has $z_V\ge1$ by the constraint above, a contradiction to the equality for $Z$. Hence $Q=\alpha$ (inside star) or $Q=0$ and $Z=0$ (exterior star). No mixed equality case is possible.

The value from (1) is $NA+\max(\alpha G,NH)$. The identities $\alpha=(d/n)N$, $D=(b/s)B$, $J_a=(1-a/s)A$ convert precisely to the two announced sizes $M_X,M_Y$. This completes the classification of every maximum in every regime.

$\square$

## Related work and scope
The sufficiently-large-$m$ inside-star classification and the complementary fibre construction are due to Li et al. [3, Lemma 13, pp. 7–9]. Their paper also gives the complement-pair construction at $m=2k$ for the distinct complete-family problem (Proposition 8); here the available family is closed under complementation at that boundary. Wang and Zhang [5, Theorem 1.1] characterize maxima on two equal-size blocks when both trace sizes are at most half the block size. That range differs from our $c>n/2$. Frankl [1, Theorem 4] determines the maximum size for the separate complete-family restriction of Problem 3, not these two trace levels. The present result covers the literal Problem 12 range and the larger numerical range above; no absolute priority claim is made.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/eeab6d048f5a3c06f36ffe517f967588335aeacd/results/combinatorics-and-graph-theory/li-chen-huang-lih-complementary-trace-intersection/lean) verifies the literal finite-set family model, the four regimes and all equality cases, including both star types at a tie, and the extension dropping $n<2k-3$. The single explicit mathematical input is the iterated Lovász shadow theorem with equality for positive lower ranks, as derived from [2, pp. 1686–1687] in the proof. Mathlib already provides the [integer-threshold shadow bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L301) and a [complement-shadow proof of the Erdős–Ko–Rado size bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L347); these do not supply the real-parameter equality theorem used here. That input remains an explicit premise, not discharged by these earlier formalizations. All 29 modules were independently replayed and the 28 Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the complementary-fibre shadow-chord argument, formalized the revised proof and checked the sources. Alexey Kravatskiy directed and curated the work.
## AI Reviewers
Independent AI reviewers checked the sources, proof and formal correspondence and replayed the Lean modules. This is AI verification, not human peer review.
## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/e99aeaa580192520565c43dec8f01d61219fad27/results/combinatorics-and-graph-theory/li-chen-huang-lih-complementary-trace-intersection/note.pdf) used differential concavity and a separate averaging proof of the expansion bound. We replace these with finite-product secant comparisons and a direct complementary-shadow argument, clarify the endpoint cases and add formal verification. The results are unchanged.

## References

[1] Peter Frankl. *Erdős–Ko–Rado theorem for a restricted universe*. Electronic Journal of Combinatorics 27(2):P2.18, 2020. [doi:10.37236/8682](https://doi.org/10.37236/8682)

[2] Peter Keevash. *Shadows and intersections: stability and new proofs*. Advances in Mathematics 218(5):1685–1703, 2008. [doi:10.1016/j.aim.2008.03.023](https://doi.org/10.1016/j.aim.2008.03.023) · [arXiv:0806.2023v1](https://arxiv.org/abs/0806.2023v1)

[3] Wei-Tian Li, Bor-Liang Chen, Kuo-Ching Huang and Ko-Wei Lih. *Intersecting k-uniform families containing all the k-subsets of a given set*. Electronic Journal of Combinatorics 20(3):P38, 2013. [doi:10.37236/3213](https://doi.org/10.37236/3213) · [arXiv:1304.1861v1](https://arxiv.org/abs/1304.1861v1)

[4] Jun Wang and Huajun Zhang. *Cross-intersecting families and primitivity of symmetric systems*. Journal of Combinatorial Theory, Series A 118(2):455–462, 2011. [doi:10.1016/j.jcta.2010.09.005](https://doi.org/10.1016/j.jcta.2010.09.005) · [arXiv:1007.0795v1](https://arxiv.org/abs/1007.0795v1)

[5] Jun Wang and Huajun Zhang. *Intersecting families in a subset of Boolean lattices*. Electronic Journal of Combinatorics 18(1):P237, 2011. [doi:10.37236/724](https://doi.org/10.37236/724)
