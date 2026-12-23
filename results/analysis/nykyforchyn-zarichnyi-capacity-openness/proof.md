# The question

Nykyforchyn and Zarichnyi proved open mapping theorems for all capacities and for two max- and min-type subfunctors (Nykyforchyn and Zarichnyi 2011). They ended by asking:

> “We leave it as an open question whether the maps $M^cf$ and $M_cf$ are open for an open map $f$.” *Nykyforchyn and Zarichnyi (2011), §5, p. 12 (Nykyforchyn and Zarichnyi 2011).*

A *capacity* on a nonempty compact Hausdorff space $X$ is a monotone function $c$ on its closed sets with $c(\varnothing)=0$, $c(X)=1$ and the following upper semicontinuity: if $c(F)<a$, some open $U\supset F$ satisfies $c(K)<a$ for every closed $K\subset U$. Put $c(U)=\sup_{K\subset U}c(K)$ for open $U$, taking the supremum over compact $K$. The subbasic conditions on capacities are $c(F)<a$ for $F$ closed and $c(U)>a$ for $U$ open. We write $M_{\mathrm{conc}}(X)$ for *concave* capacities, which satisfy $$c(F\cup G)+c(F\cap G)\leq c(F)+c(G),$$ and $M_{\mathrm{conv}}(X)$ for *convex* capacities, with the reverse inequality. Define $(f_*c)(F)=c(f^{-1}(F))$.



**Theorem 1**. *For a continuous surjection $f:X\to Y$ of nonempty compact Hausdorff spaces, the following are equivalent:*

1.  *$f_*:M_{\mathrm{conc}}(X)\to M_{\mathrm{conc}}(Y)$ is open;*

2.  *$f_*:M_{\mathrm{conv}}(X)\to M_{\mathrm{conv}}(Y)$ is open;*

3.  *$Y$ is finite or $f$ is a homeomorphism.*



# Two incompatible line extensions

For a list of linear subspaces, give a label set the rank of the sum of its subspaces. This rank is monotone and submodular. In $\mathbb R^3$ use the same planes $a=\langle e_1,e_2\rangle$, $b=\langle e_1,e_3\rangle$ in the following two lists: $$\begin{array}{c|c|c}
  &\text{third plane }c&\text{extra line}\\ \hline
 A &\langle e_1,e_2+e_3\rangle & x=\langle e_1\rangle\\
 B &\langle e_2,e_3\rangle & y=\langle e_1\rangle .
\end{array}$$ Write $r_A,r_B$ for their ranks. The ranks agree on $abc$: the values are $0,2,3,3$ according to subset size. In both lists each of $a,b$ contains the extra line, but $r_A(cx)=2$ and $r_B(cy)=3$. Juxtaposition denotes union of labels.



**Lemma 2**. *No monotone submodular function $h$ on the subsets of $abcxy$ extends both $r_A$ and $r_B$.*





*Proof.* Submodularity on $ax,ay$ gives $h(axy)=2$; likewise $h(bxy)=2$. Hence $$h(xy)\leq h(axy)+h(bxy)-h(abxy)\leq 2+2-3=1.$$ Since $h(x)=1$, submodularity on $cx,xy$ now gives $h(cxy)\leq 2+1-1=2$, contradicting $h(cy)=3$. ◻



A rank divided by three gives a concave capacity on the labels. Placing the labels at points of a compact space gives the capacity that evaluates a set by the labels it contains. The same rule holds on open sets. We shall also use a *top label*, whose subspace is all of $\mathbb R^3$: any set containing it has rank three.

# A neighborhood with non-open image

Suppose $Y$ is infinite and $f$ is not injective. Choose a nonisolated $t\in Y$ and two distinct points $x_0,x_1\in f^{-1}(u)$, allowing $u=t$. Choose distinct $p_a,p_b,p_c$ outside $\{u,t\}$, and choose one point of $X$ over each. Place the three plane labels of $A$ at these representatives, $x$ at $x_0$, and a top label at $x_1$. If $u\ne t$, put a second top label over $t$. Call the resulting normalized capacity $\alpha$.

On $Y$, place the plane labels of $B$ at $p_a,p_b,p_c$, put top labels at $u$ and $t$ (one if they coincide), and put $y$ at a moving point $s\to t$ different from all these points. The resulting capacities $\beta_s$ converge to $f_*\alpha$. Indeed, for a convergent net of positions of finitely many labels, those whose limits lie outside a closed set eventually stay outside, and those whose limits belong to an open set eventually stay inside. Monotonicity then gives both subbasic convergence tests. At the limit, a set containing $u$ or $t$ has rank three, and other sets only see the common ranks on $abc$. Nonisolation gives such a net, without any countability assumption.

Choose pairwise disjoint closed neighborhoods $V_a,V_b,V_c$ of $p_a,p_b,p_c$ avoiding $u,t$, and take $s$ outside their union. Set $R_i=f^{-1}(V_i)$ for $i=a,b,c$. Choose a closed neighborhood $R_x$ of $x_0$ missing all other source labels. For each $D\subseteq abcx$ write $R_D=\bigcup_{i\in D}R_i$. No source label belongs to its boundary; thus $\alpha(\operatorname{int}R_D)=\alpha(R_D)$. By the subbasic conditions, $\gamma\mapsto\gamma(R_D)$ is continuous at $\alpha$. Moreover $3\alpha(R_D)=r_A(D)$.

The monotone submodular functions $h:2^{abcxy}\to[0,3]$ with $h|_{abcy}=r_B$ form a compact polytope. Its projection onto the $abcx$ coordinates misses $r_A$ by Lemma <a href="#rank" data-reference-type="ref" data-reference="rank">2</a>. Thus there is a neighborhood $O$ of $\alpha$ in $M_{\mathrm{conc}}(X)$ such that no row vector $(3\gamma(R_D))_{D\subseteq abcx}$, $\gamma\in O$, belongs to this projection.

If $f_*\gamma=\beta_s$ for some $\gamma\in O$, add the closed set $R_y=f^{-1}(\{s\})$ and define $$h(D)=3\gamma\left(\bigcup_{i\in D}R_i\right)\quad(D\subseteq abcxy).$$ This is monotone and submodular even when $R_x$ meets $R_y$: unions are preserved and $R_{D\cap D'}\subseteq R_D\cap R_{D'}$. For $D\subseteq abcy$ the union is the full inverse image of the corresponding sets among $V_a,V_b,V_c,\{s\}$, so $h(D)=r_B(D)$. This contradicts the choice of $O$. Its image contains $f_*\alpha$ but misses the converging net $\beta_s$, proving nonopenness.

# Finite targets and duality

When $Y$ is finite, $P=M_{\mathrm{conc}}(Y)$ is a finite-dimensional polytope, and $f$ admits a continuous section $\sigma$. Fix $\gamma\in M_{\mathrm{conc}}(X)$ and $d=f_*\gamma$. If $P$ is not a singleton, choose $\delta>0$ such that $d+\delta v\in P$ for every feasible unit direction $v$ from $d$. Such a $\delta$ exists: constraints active at $d$ hold on the whole feasible ray, while each of the finitely many inactive constraints has positive slack. Work in the affine hull of $P$. For $d'$ near $d$, write $d'=(1-\varepsilon)d+\varepsilon z$, where $z\in P$ and $\varepsilon=\|d'-d\|/\delta$. A lift is $$(1-\varepsilon)\gamma+\varepsilon\sigma_*z.$$ It is close to $\gamma$ uniformly in $z$ as $\varepsilon\to0$: evaluations on closed sets change by at most $\varepsilon$, and an open-set lower bound can be checked on a compact witness. This proves openness, also immediate for a singleton target polytope. Homeomorphisms induce homeomorphisms.

Finally the natural capacity duality $\widetilde c(F)=1-c(X\setminus F)$ is a homeomorphic involution (Nykyforchyn and Zarichnyi 2011, sec. 2). It commutes with pushforward since a compact witness in $f^{-1}(U)$ has compact image in $U$. It exchanges supermodularity and submodularity: both inequalities extend from closed sets to open ones. For supermodularity approximate the two terms on the left of $c(U)+c(V)\le c(U\cup V)+c(U\cap V)$ from below. For submodularity take compact $K\subset U\cup V$, $L\subset U\cap V$ and split $K=K_U\cup K_V$ into compact sets in $U,V$, using normality. Apply submodularity to $K_U\cup L,K_V\cup L$, then take suprema. Taking complements gives the asserted exchange and completes the proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.

# Related Work

Nykyforchyn and Zarichnyi’s positive results for other capacity classes do not restrict to these two subfunctors (Nykyforchyn and Zarichnyi 2011). Radul’s open mapping result concerns exact capacities, a different class (Radul 2026). The finite obstruction is a special case of the nonamalgamable one-element polymatroid extensions in Csirmaz (Csirmaz 2020, Example 14). Here it is realized by closed sets in the source of every noninjective surjection with infinite target. No finite discrete map alone would give a counterexample.

#### AI Usage.

OpenAI Dot’s topology research agent developed the moving-label construction, the classification of all compact surjections and the proof using finite subspace ranks.

#### AI Reviewers.

A second OpenAI Dot agent independently checked the rank obstruction, the moving labels over distinct or coincident fibers, compact separation of the possible rank vectors, the finite-target lifting argument and capacity duality. No human or proof-assistant verification is claimed.





Csirmaz, László. 2020. “One-Adhesive Polymatroids.” *Kybernetika* 56 (5): 886–902. <https://doi.org/10.14736/kyb-2020-5-0886>.





Nykyforchyn, Oleh, and Michael Zarichnyi. 2011. “Open Mapping Theorems for Capacities.” *Fundamenta Mathematicae* 211: 1–13. <https://doi.org/10.4064/fm211-1-1>.





Radul, Taras. 2026. “On Exact Capacities.” arXiv:2603.20478, version 4. <https://arxiv.org/abs/2603.20478v4>.




