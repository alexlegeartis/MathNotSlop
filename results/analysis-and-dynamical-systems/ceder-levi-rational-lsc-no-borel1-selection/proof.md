# The historical question

The original Question 8 is on p. 27 of (Ceder and Levi 1985); it asks for a Borel 1 selection for $\Phi:\mathbb R\to\mathcal F(\mathbb Q)$, where values are nonempty closed subsets and $\Phi$ is lower semicontinuous (inverse images of open sets in the sense of hitting are open). Question 4 on p. 24 asks for a closed-valued lower class 1 multifunction between metric spaces with no Borel 1 selection; the Addendum credits Šlęzak (Ślęzak 1983) with a witness under CH. We give one construction for both scopes, not two independent discoveries.

# A universal code for first-class functions

Let $D\subset(0,1)$ be a closed Cantor set homeomorphic to $\prod_{n\ge2}\{1,\ldots,n\}$. Fix a countable dense sequence $(u_i)$ in $C(\mathbb R,\mathbb R)$ with the compact-open topology. For a point $x\in D$ with code $(a_n(x))$, define $$h_n(x)=u_{a_n(x)}(x).$$ Each $h_n$ is continuous on $D$ and extends continuously to $\mathbb R$. For every Borel class 1 real function $g$ on $\mathbb R$, there is $x\in D$ such that $h_n(x)\to g(x)$. Indeed by the Lebesgue–Hausdorff theorem such $g$ is a pointwise limit of continuous functions. Approximate the $j$th continuous approximant uniformly on $[-j,j]$ by $u_{i_j}$ to error $1/j$. Choose increasing block starts $n_j\ge i_j$ and let $a_n=i_j$ for $n_j\le n<n_{j+1}$, with arbitrary valid initial coordinates. At each point of $D$ the resulting approximants converge to $g$, and in particular at its own coded point. This diagonal coding is in the spirit of Grande’s earlier class-2 graph construction credited by (Ceder and Levi 1985); we use it below in a different setting.

# Closed triggers and rational holes

Enumerate $\mathbb Q$ without repetitions as $(q_i)_{i\ge1}$. Choose $0<\delta_i<2^{-i}$ and positive irrational $r_{i,N}$ strictly decreasing to zero with $N$, with $$r_{i,N}\le 2^{-i-N}\min(1,\min_{j<i}|q_i-q_j|),$$ where the inner minimum is omitted for $i=1$. Define closed trigger sets $$T_{i,N}=\{x:|h_n(x)-q_i|\le\delta_i\text{ for every }n\ge N\}$$ and $$\Phi(x)=\mathbb Q\setminus
 \bigcup_{(i,N):\ x\in T_{i,N}}(q_i-r_{i,N},q_i+r_{i,N}).$$ For each $x$ the active center intervals are bounded: any two active centers have distance at most $\delta_i+\delta_j$, by taking a common sufficiently late index of the sequence $h_n(x)$. Hence $\Phi(x)$ is nonempty and closed relative to $\mathbb Q$.

We show more: each $q\in\Phi(x)$ has a real neighborhood $J$ with $J\cap\mathbb Q\subset\Phi(x)$. If only finitely many distinct centers are active, each contributes at most one interval, the one of largest radius; their endpoints are irrational, so any feasible rational has positive distance from their union. If infinitely many distinct centers are active, their radii and $\delta_i$ tend to zero. The active centers with large indices show that $(h_n(x))$ is Cauchy, with limit $v$. Each active center is within $\delta_i$ of $v$, and thus the only possible accumulation point of the holes is $v$. If $v$ is rational, then its own trigger is eventually active, so $v\notin\Phi(x)$. A feasible rational $q\ne v$ is separated from all but finitely many active centers and their intervals, and from the remaining finite collection as before.

# Lower semicontinuity

Let $V$ be open in $\mathbb Q$ and $q\in V\cap\Phi(x)$. Choose the preceding $J$ sufficiently small that $J\cap\mathbb Q\subset V$. Select two distinct sufficiently high-index rationals $q_l,q_m\in J$, with disjoint closed $\delta_l$ and $\delta_m$ neighborhoods. This is possible by choosing two disjoint subintervals of $J$, then high indices inside each, since $\delta_i\to0$. For $q_l$, no hole centered at $q_i$ with $i>l$ can contain it by the radius bound. For $i<l$ only finitely many $N$ can give a hole reaching $q_l$. These finitely many corresponding triggers are absent at $x$ since $q_l$ is feasible. As the triggers are closed, they remain absent on a neighborhood of $x$. Apply the same argument to $q_m$ and intersect the two neighborhoods.

At any point $x'$ of this common neighborhood, if both $q_l$ and $q_m$ are excluded they must each be excluded by their own center triggers. But such simultaneous triggers would require sufficiently late $h_n(x')$ in the two disjoint closed neighborhoods, which is impossible. Thus at least one of $q_l,q_m$ lies in $\Phi(x')\cap V$. The hitting inverse of every open $V$ is open, proving lower semicontinuity.

# No first-class selection and optimal upper class

Suppose $g:\mathbb R\to\mathbb Q$ is a Borel 1 selection. Viewed as a real function it is Borel 1. The coding gives $x\in D$ with $h_n(x)\to g(x)=q_i$. Then $x\in T_{i,N}$ for large $N$, so $q_i\notin\Phi(x)$, contradiction. This proves Question 8 has a negative answer and gives a ZFC affirmative existence answer to Question 4 (an open hitting inverse on a metric domain is $F_\sigma$, hence lower class 1).

Conversely, for any nonempty closed-valued lower semicontinuous $\Psi:\mathbb R\to\mathcal F(\mathbb Q)$, the set $\{x:q_i\in\Psi(x)\}$ is $G_\delta$ as the intersection of hitting inverses of rational neighborhoods of radii $1/n$. Selecting the first feasible $q_i$ gives singleton fibers in $\Delta^0_3$ (finite Boolean combinations of $G_\delta$ sets). The inverse image of every open set is a countable union of these fibers, hence $\Sigma^0_3$. Thus a Borel 2 selection always exists, and the bound is sharp.

# A Polish-space characterization

For a Borel subspace $Y$ of a Polish space, the following are equivalent:

1.  $Y$ is Polish (admits a compatible complete separable metric).

2.  Every nonempty closed-valued lower semicontinuous multifunction from the Cantor space to $Y$ has a Borel 1 selection.

Sufficiency follows from the selection theorem quoted as Theorem 3 in (Ceder and Levi 1985), since lower semicontinuity on a metric domain implies lower class 1. For necessity, a non-Polish Borel subspace contains a relatively closed copy $Q'$ of $\mathbb Q$ by the Hurewicz theorem ((Kechris 1995), Corollary 21.21). Our multifunction restricted to the coding Cantor set $D$ still has no Borel 1 selection: continuous approximants on $D$ can be continuously extended to $\mathbb R$, and the same diagonal coding argument works for every Borel 1 real function on $D$. Transport the rational values by a homeomorphism $\mathbb Q\to Q'$. Closedness in $Y$ follows from relative closedness of $Q'$, and lower semicontinuity follows by intersection with open subsets of $Q'$. A Borel 1 selection in $Y$ would give one in $\mathbb Q$ via the inverse homeomorphism, contradiction. Thus completeness is essential precisely in this Borel subspace class; no claim is made for arbitrary non-Borel spaces.

# AI Usage

OpenAI Dot screened the historical questions and derived the universal coding and closed-trigger construction, with the conditional prior answer explicitly credited.

# AI Reviewers

The root independently checked the original definitions, coding, nonempty relative closedness, local rational holes, lower semicontinuity, and the diagonal contradiction. No human peer review or formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-cl" class="csl-entry">

Ceder, Jack G., and Sandro Levi. 1985. “On the Search for Borel 1 Selections.” *Časopis Pro Pěstování Matematiky* 110 (1): 19–32. <https://doi.org/10.21136/CPM.1985.118219>.

</div>

<div id="ref-kechris" class="csl-entry">

Kechris, Alexander S. 1995. *Classical Descriptive Set Theory*. Vol. 156. Graduate Texts in Mathematics. Springer.

</div>

<div id="ref-slezak" class="csl-entry">

Ślęzak, W. 1983. “Some Counterexamples in Multifunction Theory.” *Real Analysis Exchange* 8: 494–501.

</div>

</div>
