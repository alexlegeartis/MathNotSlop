# Two questions and an example

> Characterize the category of $\mathbb P$-algebras.  
> Is the space of $p$-adic numbers a $\mathbb P$-algebra? *Hubal’ and Zarichnyi (Hubal’ and Zarichnyi 2008, Problems 6.1 and 6.2, p. 236).*

Here $P_cX$ consists of probabilities with compact support. Its ultrametric is the infimum of all $s>0$ for which the two measures agree on each open $s$-ball. The unit is $x\mapsto\delta_x$ and multiplication takes the mixture of a probability of probabilities. An algebra is a nonexpanding map $b:P_cX\to X$ evaluating Dirac masses at their points and mixtures consistently: $$b\!\left(\int \nu\,dM(\nu)\right)=b(b_*M).$$ The two-point space already admits one: give its points an order and take the minimum of the support. The assertion to the contrary between the two questions uses $fb=bP_cf$ for a homeomorphism $f$; this identity is required only of *homomorphisms of the chosen algebra*, not arbitrary homeomorphisms.

The same construction works for every ultrametric space $X$. For each closed ball $B$ of radius $R>0$ attained by a pair in $B$, order its children, the classes modulo distances $<R$ in $B$, arbitrarily. Compare distinct $x,y$ by their children in $B(x,d(x,y))$. This is a linear order: in a triple either all three lie in different children at their common maximal distance, or the two closer points share one child there. This also shows that balls are intervals. For $x<y$, the two open balls of radius $d(x,y)$ at $x,y$ are ordered in the same way. Hence lower order sections are closed. Every nonempty compact set has a least element by the finite intersection property for these lower sections. In $\mathbb Q_p$ one may instead directly compare base-$p$ expansions by their digits at the lowest exponent where they differ.

Set $b(\mu)=\min\operatorname{supp}\mu$. Equality of masses on a partition by open balls implies equality of occupied balls; the minima lie in the same leftmost occupied ball. Thus $b$ is nonexpanding. On finite mixtures of finite distributions the law says that the minimum of a finite union is the minimum of the minima. The general law follows by continuity: replace a compact family of input measures by finite representatives from its balls, then each representative by a finite distribution matching it at this resolution. This proves existence, with no completeness hypothesis.

# Classification by convex algebras on balls

A *convex algebra* is a set with operations $\sum_i\lambda_i x_i$ for ordinary finite probability vectors, invariant under relabeling, with Dirac and flattening identities. No cancellation or continuity in $\lambda_i$ is imposed. Write $X_r=X/{\sim_r}$ for $r>0$, where $x\sim_r y$ means $d(x,y)\le r$, and write $q_r:X\to X_r$. Compact supports meet only finitely many classes. For the probability metric $\widehat d$ one has $$\widehat d(\mu,\nu)\le r\quad\Longleftrightarrow\quad
  (q_r)_*\mu=(q_r)_*\nu.$$ Indeed, agreement at a given open radius persists at larger radii, since compact supports meet only finitely many relevant balls. Intersect open balls of radii decreasing to $r$ to obtain equality on closed $r$-balls. Conversely every open ball of radius $s>r$ is a union of closed $r$-classes.



**Theorem 1**. *For complete $X$, an algebra is exactly a choice of a convex algebra on each $X_r$ such that the quotient maps $X_r\to X_s$ for $r\le s$ are affine. Equivalently, it is a convex algebra on $X$ in which each operation of fixed weights is nonexpanding in the maximum metric on its inputs. Morphisms are precisely nonexpanding affine maps. The latter description, without completeness, always characterizes the finite-support monad.*





*Proof.* Evaluating finite mixtures gives convex operations by the algebra laws. If corresponding points have distances at most $r$, their mixtures with the same weights agree at scale $r$. Thus the operations are nonexpanding, and each scale quotient inherits a convex algebra. Conversely finite distributions agreeing at scale $r$ have the same aggregated weights on its occupied classes. Replacing atoms in each class by one representative and grouping their weights shows that their means agree there. This proves nonexpansion for finite-support evaluation.

Given the scale algebras, compute $b_r(\mu)\in X_r$ as the ordinary finite mean of $(q_r)_*\mu$. The resulting balls are nested by affinity. Along dyadic $r\downarrow0$ their diameters tend to zero; completeness gives exactly one point $b(\mu)$ realizing them all. Compatibility yields realization at every real scale, not just the dyadic ones. The quotient criterion makes $b$ nonexpanding. To check associativity, evaluate both sides at scale $r$. A compactly supported law $M$ on $P_cX$ meets finitely many classes at this scale. Each class has a single associated finite distribution on $X_r$; evaluating the weighted sum of these distributions equals the mean of their means. Dirac and morphism identities likewise can be checked in all quotients. ◻



The source’s abstract states the finite-support construction on all spaces and the compact-support one on complete spaces. For the compact-support monad on all spaces as in its Theorem 3.5, add the following exact condition to the compatible structures on $X_r$. For each nonempty compact $K\subset X$, partition $K$ by the closed balls of radii $2^{-n}$, $n\ge1$. Assign each node a nonnegative mass, totaling one at every level, with each parent mass the sum of its children’s masses. Take the mean of the corresponding classes in $X_{2^{-n}}$ using these weights. *The resulting closed balls must have a common point of $X$.* This condition suffices by the same construction. It is necessary because every such mass assignment is induced by a probability on $K$: the cylinder masses extend finitely additively to finite unions of cylinders, and compactness forces every disjoint cylinder-algebra partition of a clopen cylinder-algebra set to be finite after empty members are omitted. Measure extension applies and the cylinders generate the Borel sets.

This extra condition cannot simply be dropped. Let $X$ be the space of nonempty finite subsets of an infinite compact ultrametric $K$, in the Hausdorff metric. Union is nonexpanding and yields a finite-support algebra by forgetting weights. A full-support measure on the compact copy of $K$ formed by singleton sets forces the means of its finite approximations to approach $K$ itself in the Hausdorff completion. No point of $X$ realizes these approximations.

# Why weights disappear on separable spaces



**Theorem 2**. *Suppose every bounded ball meets fewer than continuum many closed $r$-balls for each $r>0$, as holds when $X$ is separable. Then every finite-support algebra is exactly a jointly nonexpanding semilattice. If $X$ is complete, the compact-support algebra is determined by the same operation: it evaluates $\mu$ at the join of $\operatorname{supp}\mu$.*





*Proof.* For fixed $x,y$, the barycentric segment $h(t)=(1-t)x+ty$ lies in $B(x,d(x,y))$, since replacing $y$ by $x$ changes the result by at most $d(x,y)$. At scale $r$, $q_rh$ is an affine image of the usual interval $[0,1]$ with fewer than continuum values. A noninjective affine image of $[0,1]$ is constant on $(0,1)$. Indeed, if $u<v$ have equal image, each interior $c$ lies inside a contracted interval $\lambda[u,v]+(1-\lambda)z$ for a small $\lambda>0$ and a suitable $z\in[0,1]$. Its endpoints have equal image by affinity, as do the points between them. Every interior fiber is therefore open in $(0,1)$, and connectedness gives the assertion.

As this holds at every scale, all binary mixtures of $x,y$ with both weights positive give the same point $x\vee y$. This operation is commutative and idempotent. It is associative: both parenthesizations equal the mean of three points with weights $1/3$, since intermediate mixtures may use arbitrary positive weights. Conversely, joining the positive-weight support in any jointly nonexpanding semilattice defines nonexpanding finite evaluation as above. In the complete case the classification extends it by limits of finite-net joins. For compact $K=\operatorname{supp}\mu$, this limit is above every point of $K$ by continuity of $\vee$; every upper bound of $K$ is above every finite-net join and hence above its limit. This proves it is the join of $K$. ◻



On an incomplete space the compact-support criterion here says exactly that the joins of finite nets of every nonempty compact $K$, as the mesh tends to zero, converge in $X$. Necessity follows by taking a full-support probability on $K$; all sufficiently fine nets occupy the same classes at any fixed positive resolution. The cardinal threshold cannot be increased to include continuum: on $[0,1]$ with the discrete $0/1$ ultrametric, usual real convex combinations define an algebra that retains the weights.

# Related work

Finite probability algebras in sets are the classical convex algebras. The interval argument above is a special case of the congruence theory of convex algebras (Sokolova and Woracek 2015); it was included to make the cardinal threshold explicit. The distinction from finite-order Wasserstein algebras (Mardare, Panangaden, and Plotkin 2018) matters: changing the weights on a fixed two-point support need not be a small perturbation in the metric of (Hubal’ and Zarichnyi 2008). Ball-compatible orders and the support morphism used in the example are established constructions; the latter is Proposition 3.6 in (Hubal’ and Zarichnyi 2008). Our classifications concern that paper’s probability monad, not the general compact Hausdorff probability monad.

#### AI Usage.

OpenAI Dot derived the scale classification, the compact realization criterion, the weight-collapse argument and the ordered-support example, and drafted the note.

#### AI Reviewers.

A second OpenAI Dot agent checked the source questions, the finite-space correction, the compatible quotients and compact tree test, the separable classification and the minimum-support example. No formal verification is claimed.





Hubal’, O. B., and M. M. Zarichnyi. 2008. “Probability Measure Monad on the Category of Ultrametric Spaces.” *Applied General Topology* 9 (2): 229–37. <https://doi.org/10.4995/agt.2008.1803>.





Mardare, Radu, Prakash Panangaden, and Gordon D. Plotkin. 2018. “Free Complete Wasserstein Algebras.” *Logical Methods in Computer Science* 14 (3). <https://doi.org/10.23638/LMCS-14(3:19)2018>.





Sokolova, Ana, and Harald Woracek. 2015. “Congruences of Convex Algebras.” *Journal of Pure and Applied Algebra* 219. <https://doi.org/10.1016/j.jpaa.2014.10.005>.




