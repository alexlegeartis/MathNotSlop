# Totally Nonseparable Scores Without a Common Denominator (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A vector of individually elicitable properties can admit a totally nonseparable differentiable score without being coordinatewise linked to ratios of expectations with one common denominator. For the ratios of positive block probabilities along the edges of any finite rooted tree, the categorical log score in ratio coordinates is strictly proper and every mixed report derivative is nonzero. A common denominator after separate invertible scalar links exists exactly when the tree is a star. The four-outcome path refutes Conjecture 14 of Frongillo and Kash (2015); block replication gives examples with joint-report fibers of arbitrarily large dimension.

## Original question

Frongillo and Kash, [*Vector-Valued Property Elicitation*](https://proceedings.mlr.press/v40/Frongillo15.html), COLT 2015, PMLR 40, pp. 710–727, [Conjecture 14, p. 717 (PDF p. 8)](https://proceedings.mlr.press/v40/Frongillo15.pdf#page=8), ask whether a vector of individually elicitable scalar properties admits a totally nonseparable differentiable score precisely when “each $\gamma_i$ is a link of a ratio of expectations with the same denominator”. Their precise condition is the existence of functions $b,\phi_i:\Omega\to\mathbb R$ and invertible scalar links $\psi_i:\mathbb R\to\mathbb R$ such that
$$
\gamma_i(p)=\psi_i^{-1}\left(\frac{\mathbb E_p\phi_i}{\mathbb E_pb}\right).
$$
The denominator must be defined on the domain. The conjecture permits any convex set $\mathcal P$ of probability distributions. In its Definitions 4, 5 and 12, a strictly proper score is uniquely maximized in expectation at the true report, and total nonseparability prohibits any decomposition as a sum over two disjoint nonempty report blocks on every nonempty open subset of the report image. We show that the necessity direction is false.

## Tree ratios

Let $T=(V,E)$ be a finite tree with $m\ge2$ vertices, rooted at $o$ and oriented from parent to child. Partition a finite outcome set $\Omega$ into nonempty blocks $(B_v)_{v\in V}$ and take $\mathcal P$ to be the strictly positive probability distributions on $\Omega$. Write $P_v(p)=p(B_v)$. For $e=(u,v)$ set
$$
\gamma_e(p)=\frac{P_v(p)}{P_u(p)},\qquad \Gamma(p)=(\gamma_e(p))_{e\in E}.
$$

**Theorem.** Each $\gamma_e$ is smoothly elicitable, and $\Gamma(\mathcal P)=(0,\infty)^E$. The joint property admits a smooth totally nonseparable strictly proper score. Its components have a common-denominator representation as in Conjecture 14 if and only if $T$ is a star.

### Strict propriety

For one edge $e=(u,v)$, define the report-$t$ score, for $t>0$, by
$$
s_e(t,\omega)=
\begin{cases}
\log(t/(1+t)),&\omega\in B_v,\\
-\log(1+t),&\omega\in B_u,\\
0,&\text{otherwise}.
\end{cases}
$$
Its expected derivative is $(P_v-P_ut)/(t(1+t))$. It is positive before $P_v/P_u$ and negative afterwards, giving a unique maximum there.

For a vector report $r=(r_e)_{e\in E}\in(0,\infty)^E$, let $E(o,v)$ be the edges of the root-to-$v$ path and put
$$
w_v(r)=\prod_{e\in E(o,v)}r_e,\qquad
Z(r)=\sum_{v\in V}w_v(r),\qquad Q_v(r)=w_v(r)/Z(r).
$$
Here $w_o=1$. The positive probabilities $Q_v$ have the prescribed edge ratios. Conversely, given positive block masses $P_v$ summing to one, their edge ratios give $P_v=P_ow_v(r)$ and hence $P_v=Q_v(r)$. Every report is realized by distributing the positive masses within their blocks.

Define
$$
S(r,\omega)=\log Q_v(r)\quad(\omega\in B_v).
$$
Its expected value $\sum_vP_v\log Q_v(r)$ is uniquely maximized at $Q=P$, since $\log x\le x-1$ yields
$$
\sum_v P_v\log(Q_v/P_v)\le\sum_v(Q_v-P_v)=0,
$$
with equality only when $Q_v=P_v$ for every $v$. The inverse just proved yields the unique truthful report. The score is finite and smooth throughout the orthant. Restricting it to any open set of reports preserves strict propriety there.

### Nonseparability

For each edge $e$ let $D_e$ be the descendant vertex set separated from the root when $e$ is deleted, and let $x_e=\log r_e$. Then
$$
\log w_v(r)=\sum_e x_e\,\mathbf 1_{v\in D_e},\qquad
S(r,\omega)=\log w_v(r)-\log Z(r)\quad(\omega\in B_v).
$$
If $J$ is a random vertex with law $Q(r)$, differentiation of the finite exponential sum gives
$$
\frac{\partial^2\log Z}{\partial x_f\,\partial x_e}
=\operatorname{Cov}_{Q(r)}(\mathbf1_{J\in D_e},\mathbf1_{J\in D_f}).
$$
Two distinct descendant sets are either disjoint or strictly nested. The covariance in the former case is $-Q(D_e)Q(D_f)<0$; if $D_f\subset D_e$, it is $Q(D_f)(1-Q(D_e))>0$. All these inequalities are strict because the sets are nonempty and proper and the masses are positive. Consequently, for $e\ne f$,
$$
\frac{\partial^2S}{\partial r_f\,\partial r_e}
=-\frac{\operatorname{Cov}_{Q(r)}(\mathbf1_{J\in D_e},\mathbf1_{J\in D_f})}{r_e r_f}\ne0.
$$
This holds for every outcome. On any nonempty open subset of the report orthant, a sum of functions of two disjoint nonempty report blocks has zero alternating difference around every small coordinate rectangle with one coordinate in each block. Dividing by the side lengths and taking a limit would force the corresponding mixed derivative of $S$ to vanish, a contradiction. This argument requires no differentiability of the hypothetical summands. Adding an outcome-only function cannot change it. For a single edge there is no nontrivial report split.

### The common-denominator obstruction

**Lemma.** Let $B_u,B_v$ be disjoint nonempty blocks and let $A,B$ be real functions on $\Omega$ with $B\cdot p\ne0$ for every $p\in\mathcal P$. If an injective function $c:(0,\infty)\to\mathbb R$ satisfies
$$
A\cdot p=c(P_v/P_u)B\cdot p\qquad(p\in\mathcal P),
$$
then $A$ and $B$ belong to $\operatorname{span}(\mathbf1_{B_u},\mathbf1_{B_v})$.

**Proof.** For $t>0$ put $h_t=\mathbf1_{B_v}-t\mathbf1_{B_u}$. Every strictly positive vector $z$ with $h_t\cdot z=0$ can be normalized to a positive probability distribution with ratio $t$. Homogeneity gives $(A-c(t)B)\cdot z=0$. Such vectors form a nonempty relatively open subset of the hyperplane $h_t^\perp$. A linear functional vanishing there vanishes throughout the hyperplane; therefore $A-c(t)B=d_th_t$ for some real $d_t$. For two distinct positive values $s,t$, subtract the identities and use $c(s)\ne c(t)$ to obtain
$$
B\in\operatorname{span}(h_s,h_t)
=\operatorname{span}(\mathbf1_{B_u},\mathbf1_{B_v}).
$$
Either identity gives the same conclusion for $A$. $\square$

Apply the lemma to each edge with $A=\phi_e$, $B=b$, $c=\psi_e$ if a common-denominator representation exists. The block indicators are linearly independent. Thus $b$ belongs to the intersection of the two-block spans indexed by all edges, which equals the span of indicators of vertices common to every edge. If there is no such vertex, $b=0$, contradicting the defined ratio. Hence all edges share a vertex, and $T$ is a star.

Conversely, for a star with center $z$ take $b=\mathbf1_{B_z}$. On an edge directed from $z$ to $v$ take $\phi_e=\mathbf1_{B_v}$ and the identity link. On an edge directed from $u$ to $z$ take $\phi_e=\mathbf1_{B_u}$ and the reciprocal link on $(0,\infty)$, extended to a bijection of $\mathbb R$ by the identity on $(-\infty,0]$. The representation follows. This proves the theorem.

## Four-outcome counterexample

For singleton blocks and the path rooted at outcome $4$, let $r_1=p_1/p_2$, $r_2=p_2/p_3$, $r_3=p_3/p_4$. The joint score is $\log Q_j(r)$ upon outcome $j$, where
$$
Q(r)=\frac{(r_1r_2r_3,r_2r_3,r_3,1)}{1+r_3+r_2r_3+r_1r_2r_3}.
$$
Every mixed derivative is strictly negative. A common denominator would belong to each of the spans of coordinate indicators indexed by $(1,2),(2,3),(3,4)$; their intersection is zero. This disproves the necessity in Conjecture 14.

For larger blocks the joint report fixes just the positive block masses. Each fiber is a product of the interiors of simplices with total dimension $\sum_v(|B_v|-1)=|\Omega|-m$. Thus the obstruction persists even when the joint report does not determine the full outcome law. The ordinary sum of scalar scores remains a separable proper alternative; the conjecture concerns existence of a totally nonseparable score, not exclusivity.

## Related Work

The categorical logarithmic score and its strict propriety are classical [Good (1952)](https://doi.org/10.1111/j.2517-6161.1952.tb00104.x), [Gneiting and Raftery (2007)](https://doi.org/10.1198/016214506000001437). Scalar ratio elicitation is treated in [Gneiting (2011), Eq. (22)](https://doi.org/10.1198/jasa.2011.r10138). The path coordinates are the classical adjacent-category odds: [Agresti (2002), §7.4.1, p. 286, Eqs. (7.9)–(7.10)](https://doi.org/10.1002/0471249688) gives the logarithms of these odds and their relation to baseline-category logits. Neither this parameterization nor the ordinary multinomial likelihood is new. The source itself proves common-denominator sufficiency in Eq. (10) and characterizes its scores in Theorem 13.

[Fissler and Ziegel (2016)](https://doi.org/10.1214/16-AOS1439), Section 4, establish separability under their condition (V4) and describe the common-denominator class under (V5). In their [preprint, Proposition 4.1 and Corollary 4.2](https://arxiv.org/abs/1503.08123), condition (V4) requires that the expected derivative of one scalar identification function can vary along a fixed joint report fiber while all other derivatives agree. For our identification function $V_e(t,\omega)=t\mathbf1_{B_u}(\omega)-\mathbf1_{B_v}(\omega)$, the expected derivative is $P_u$, which is fixed along every joint fiber. Thus (V4) fails even for fibers of large dimension; their separability theorem does not apply. Their negative answer to a different Frongillo–Kash conjecture about vectors with nonelicitable components is also distinct: all components here are elicitable. Their [2021 correction](https://doi.org/10.1214/20-AOS2014) does not remove the fiber-variation assumption.

The contribution here is the explicit projective common-denominator obstruction and the resulting exact tree-star criterion, not the underlying scoring rule or the use of a joint change of coordinates. The necessity implication in Conjecture 14 is false, while the established sufficient condition remains intact.

## AI Usage

OpenAI Dot developed and drafted the mathematical argument.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical proof and the related literature, including the classical adjacent-category odds construction.
