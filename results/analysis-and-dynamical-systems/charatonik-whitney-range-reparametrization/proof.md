# The range-change question

Let $2^X$ denote the nonempty compact subsets of a compact metric continuum $X$, with Hausdorff distance $d_{\mathrm{H}}$. A Whitney map $\mu:2^X\to[0,\mu(X)]$ is continuous, vanishes on singletons, and is strictly increasing under proper inclusion. Charatonik (Charatonik 1985, Question 10, p. 538) asks about a change of scale:

> For a given $\mu$, is there a homeomorphism of its range into $[0,\infty)$ “such that $h\circ\mu$ is a Whitney map satisfying (3)”?

Here (3) means that for all $A\subseteq B$ and $C$ in $2^X$, $$\label{diminish}
\nu(B\cup C)-\nu(A\cup C)\leq \nu(B)-\nu(A).$$ By (Charatonik 1985, Proposition 3), this implies that $$D_\nu(P,Q)=\nu(P\cup Q)-\min\{\nu(P),\nu(Q)\}$$ is a metric. A homeomorphism of an interval into the line is strictly monotone. Even without requiring the transformed map to be Whitney, taking $C=B$ in <a href="#diminish" data-reference-type="eqref" data-reference="diminish">[diminish]</a> forces $0\leq\nu(B)-\nu(A)$ for $A\subsetneq B$; this excludes a decreasing $h$.



**Theorem 1**. *On every nondegenerate compact metric continuum there is a Lipschitz Whitney map $\mu$ such that, for every continuous strictly increasing $h$ on its range, $D_{h\circ\mu}$ fails every triangle inequality with a finite multiplicative constant. The same statement, without the Lipschitz qualification, holds for a residual family of normalized Whitney maps in the uniform topology. In particular, Question 10 has a negative answer.*



# Two small individual changes and one large joint change

For a compact set $R$ write $Rx=R\cup\{x\}$ and $Rxy=R\cup\{x,y\}$.



**Lemma 2**. *Let a family of base sets $R$ have $\mu$-values covering $[a,b]$ with $a<b<\mu(X)$. Suppose for each integer $m\geq2$ there are arbitrarily small $\eta>0$ such that for every base set $R$ one can find $x,y$ with $$\max\{\mu(Rx),\mu(Ry)\}<\mu(R)+\eta,
\qquad \mu(Rxy)>\mu(R)+m\eta .$$ Then $D_{h\circ\mu}$ satisfies no finite-constant triangle inequality for any continuous strictly increasing $h$.*





*Proof.* Suppose $D_\nu(Rx,Ry)\leq c[D_\nu(Rx,R)+D_\nu(R,Ry)]$ for $\nu=h\circ\mu$. The two terms on the right are single-addition increments. Since the base levels cover $[a,b]$, for all sufficiently small witnessing $\eta$, $$h(u+m\eta)-h(u)\leq(2c+1)[h(u+\eta)-h(u)]\qquad(a\leq u\leq b).$$ Write $J(v)$ for the integral of $h(u+v)-h(u)$ over this interval. Changes of variables give $J(v)=\int_b^{b+v}h-\int_a^{a+v}h$, so $J(v)/v\to h(b)-h(a)>0$. Integrating the inequality, dividing by $\eta$ and letting $\eta\downarrow0$ yields $m\leq 2c+1$. Choose $m>2c+1$. ◻



#### An explicit counterexample on an interval.

Take $X=[-1,2]$ and let $\chi(x)$ equal $-x^2$ on $[-1,0]$, $x$ on $[0,1]$, and $1+(x-1)^2$ on $[1,2]$. This is an increasing Lipschitz homeomorphism. Set $$W(A)=\frac13\int_{-1}^2\operatorname{osc}_{a\in A}|t-\chi(a)|\,dt,\qquad
\mu(A)=W(A)+\min\{\max_{a\in A}(-a)_+,\max_{a\in A}(a-1)_+\}.$$ Here $\operatorname{osc}$ denotes maximum minus minimum. The integral is Whitney: if $b\in B\setminus A$ with $A\subset B$, then at $t=\chi(b)$ the minimum drops strictly and the maximum cannot drop. By continuity this improvement holds on an interval of positive length. The extra term is isotone and vanishes on singletons. Both terms are Lipschitz in $d_{\mathrm{H}}$.

Take $R_z=\{0,z,1\}$, $0\leq z\leq 1/2$. Its levels cover a nontrivial interval by continuity and strict inclusion at the endpoints. Adjoining $-\epsilon$ or $1+\epsilon$ separately changes $W$ by at most $2\epsilon^2$: after applying $\chi$, the new point is only $\epsilon^2$ away from an existing endpoint. The extra term remains zero. Adjoining both adds at least $\epsilon$ to $\mu$. Lemma <a href="#diamond" data-reference-type="ref" data-reference="diamond">2</a> applies with $\eta=\epsilon/(2m)$ as $\epsilon\downarrow0$. This already disproves the original assertion.

# Every continuum and genericity

Choose distinct points $p,q$ and a nondegenerate subcontinuum $K$ disjoint from them. To see the latter exists, take a small closed ball about a third point missing $p,q$; boundary bumping (Illanes and Nadler 1999) gives a second point in its component through the center. Fix distinct $r,s\in K$. Use base sets $R_z=\{p,q,r,z\}$, $z\in K$. For *each fixed* Whitney map $W$, connectedness of $K$ shows that the base levels cover $[W(R_r),W(R_s)]$. This interval is nontrivial by strict inclusion and lies below $W(X)$.

#### A Lipschitz example for the prescribed metric.

There are countably many $[0,1]$-valued $1$-Lipschitz functions $f_j$, each constant on neighborhoods of both $p$ and $q$, such that $W(A)=\sum_{j\geq1}2^{-j}\operatorname{osc}_A f_j$ is Whitney. Indeed, for each $A\subsetneq B$ take a positive bump with a flat top around a point of $B\setminus A$, supported off $A$ and off the marked points other than its center. Choose its height to respect the Lipschitz bound. Its oscillation is strictly greater on $B$, and remains so in a neighborhood of the pair. The subspace of proper inclusion pairs in $2^X\times 2^X$ is second countable, so countably many bumps suffice. The resulting $W$ is $2$-Lipschitz. Uniformly for $p\in R$ and $d(x,p)\leq\epsilon$, $$0\leq W(Rx)-W(R)\leq\sum_j2^{-j}|f_j(x)-f_j(p)|=o(\epsilon).$$ Indeed, any prescribed finite prefix vanishes near $p$, and the tail is bounded by its total weight times $\epsilon$. The same holds at $q$.

Choose $L>0$ so the closed $L$-balls around $p,q$ are disjoint and miss $K$. Write $\phi_p(x)=\max\{0,\min(d(p,x),L-d(p,x))\}$ and define $\phi_q$ similarly. Put $$T(A)=\min\{\max_A\phi_p,\max_A\phi_q\},\qquad \mu=W+T.$$ This adds a Lipschitz isotone term zero on singletons. For every sufficiently small $\epsilon>0$, connectedness supplies $x,y$ with $d(x,p)=d(y,q)=\epsilon$. On $R_z,R_zx,R_zy$ the term $T$ vanishes; on $R_zxy$ it equals $\epsilon$. The single changes are $o(\epsilon)$ and the joint change is at least $\epsilon$, uniformly in $z$. Lemma <a href="#diamond" data-reference-type="ref" data-reference="diamond">2</a> proves the assertion.

#### Residual failure.

The normalized Whitney maps form a Baire space $\mathcal W$: in the closed set of continuous isotone functions $2^X\to[0,1]$ vanishing on singletons and taking value $1$ at $X$, require for each $j\ge1$ a positive minimum of $W(B)-W(A)$ over the compact inclusion pairs with $d_{\mathrm{H}}(A,B)\ge1/j$, omitting empty families. These open conditions define $\mathcal W$ as a $G_\delta$.

For $n\ge2$ let $\mathcal U_n$ consist of maps admitting $x,y$ and $0<\eta<1/n^2$ such that the inequalities of Lemma <a href="#diamond" data-reference-type="ref" data-reference="diamond">2</a> hold with $m=n$ uniformly on all $R_z$. The condition is open by compactness of $K$. To prove density, choose any $W\in\mathcal W$ and $0<\lambda<1/n$ as small as desired. Put $\eta=\lambda/[2n(1+\lambda)]$. By uniform continuity choose $x\ne p,y\ne q$ so close to $p,q$ that both single $W$-increments are $<(1+\lambda)\eta$ on every $R_z$. Use nonnegative continuous bumps bounded by one, peaking at $x,y$, with disjoint supports missing $p,q,K$. Let $T$ again be the minimum of their two maxima. Then $V=(W+\lambda T)/(1+\lambda)$ is normalized Whitney and $\|V-W\|_\infty\leq\lambda$. Its single increments are $<\eta$, while the double increment is at least $\lambda/(1+\lambda)=2n\eta$. Thus $V\in\mathcal U_n$. For each $V\in\bigcap_n\mathcal U_n$ its base interval is fixed across all $n$, while $\eta<1/n^2$. Lemma <a href="#diamond" data-reference-type="ref" data-reference="diamond">2</a> finishes the proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.

# Related work and scope

Charatonik (Charatonik 1985, Proposition 1) already gave Whitney maps with and without <a href="#diminish" data-reference-type="eqref" data-reference="diminish">[diminish]</a> on every nondegenerate continuum. His negative example assigns prescribed values to three points and their subsets at one scale. Such data alone do not rule out a change of scale. Question 26.1 of Illanes and Nadler (Illanes and Nadler 1999, 216:227) restates the range-change question. Charatonik’s separate Question 9 permits replacing $\mu$ by another map with the same homeomorphism types of levels, not necessarily a reparametrization; nothing here rules this out.

#### AI Usage.

OpenAI Dot derived the varying-level obstruction, the Lipschitz examples and the residual result, and checked the original distinction between Questions 9 and 10.

#### AI Reviewers.

A second OpenAI Dot agent independently checked the uniform-level argument, the Lipschitz construction on every continuum, and the residuality proof. No human or Lean verification is claimed.





Charatonik, Włodzimierz J. 1985. “A Metric on Hyperspaces Defined by Whitney Maps.” *Proceedings of the American Mathematical Society* 94 (3): 535–38. <https://doi.org/10.1090/S0002-9939-1985-0787908-4>.





Illanes, Alejandro, and Sam B. Nadler Jr. 1999. *Hyperspaces: Fundamentals and Recent Advances*. Vol. 216. Monographs and Textbooks in Pure and Applied Mathematics. Marcel Dekker.




