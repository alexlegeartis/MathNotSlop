# Two metrics and two questions

A normalized upper-semicontinuous capacity $c$ is monotone on closed sets, with $c(\varnothing)=0$ and $c(X)=1$; if $c(F)<a$, then $F$ has an open neighborhood $U$ such that $c(B)<a$ for all closed $B\subset U$. We use capacities carried by a compact set $K$: $c(F)=c(F\cap K)$. Their space is $M(X)$, and $\operatorname{supp}c$ denotes the least compact carrier (Hubal’ 2009, 133–34). For finite sets of sites, monotone normalized Boolean functions of the site membership indicators define capacities. Their supports are exactly the essential sites.

For $r>0$, the open $r$-balls partition an ultrametric space. The raw distance $\widehat d(c,c')$ is the infimum of those $r$ for which $c,c'$ agree on every union of $r$-balls. This is equivalent to the original Choquet test: each such indicator is an admissible test, and the level sets of every admissible test are such unions. The augmented distance is $$\bar d(c,c')=\max\{\widehat d(c,c'), d_H(\operatorname{supp}c,\operatorname{supp}c')\}.$$ Hubal’ (Hubal’ 2009, Question 2, p. 138) asks, for the raw distance:

> *Is the space $M(X)$ complete if so is $X$?*

Mazurenko and Zarichnyi (Mazurenko and Zarichnyi 2014, 115–16) note that the raw answer is negative in general. They state that the augmented distance is complete on complete bases; the compact example below corrects that statement. After exhibiting expansion by pushforward under a nonexpanding map of finite spaces, they ask whether *a kind of the Open Set Condition can repair the situation*. We test ordinary open-set and strong separation directly. Injectivity and separation of different branches play different roles.

# Completeness



**Theorem 1**. *Let $X$ be a nonempty ultrametric space. The raw space $(M(X),\widehat d)$ is complete if and only if $X$ is complete and either compact or uniformly discrete. The augmented space $(M(X),\bar d)$ is complete if and only if $X$ is complete and discrete.*



For either metric, if $(x_i)$ tends to a point missing from $X$ in its completion, the Dirac capacities $\delta_{x_i}$ are Cauchy. Given a proposed compact carrier $K\subset X$, its distance from the missing point is positive. At a smaller radius the union of the balls meeting $K$ tests one for the candidate and zero eventually for the Dirac capacities. Thus $X$ must be complete.

#### The raw positive cases.

On a uniformly discrete space a raw Cauchy sequence is eventually constant. On a compact base, a raw Cauchy sequence defines a normalized monotone function $c_0$ on clopens by eventual evaluation: a clopen set is a union of $r$-balls for some $r>0$. Put $$c(F)=\inf\{c_0(U):F\subset U,\ U\text{ clopen}\}.$$ This is a normalized monotone upper-semicontinuous capacity and agrees with $c_0$ on clopens. For each fixed $r$ there are finitely many $r$-balls, so their unions stabilize simultaneously. Hence the sequence converges to $c$.

#### The raw obstruction.

Assume $X$ is complete but neither compact nor uniformly discrete. Fix an infinite separated set. Choose pairwise distinct sites $a_i,a'_i,b_i$ for $i\ge1$ with $d(a_i,a'_i)\le2^{-i}$ and $b_i$ from this separated set. This can be done recursively: deleting finitely many sites cannot make a nonuniformly discrete space uniformly discrete. Indeed if what remains were uniformly separated, a deleted site could not be its accumulation point, and the finitely many deleted sites would all be isolated with a common positive isolation bound.

Write the same letters for the membership bits of the sites. For $j=N,N-1,\ldots,1$ put $$T_{N+1,N}=1,\qquad
 T_{j,N}=\operatorname{Maj}(a_j,a'_j,b_j\wedge T_{j+1,N}),\qquad c_N=T_{1,N},$$ where $\operatorname{Maj}$ is the majority of three bits. Each $c_N$ is a finite capacity. For fixed $r$, a layer with $d(a_j,a'_j)<r$ sees equal first and second bits on any union of $r$-balls. Its output is that common bit regardless of the entire tail; hence $(c_N)$ is raw Cauchy.

If $c_N$ converged to a capacity with compact carrier $K$, it would have to contain every $b_n$. Otherwise choose $r>0$ small enough to separate all sites through layer $n+1$ and to keep the $b_n$-ball disjoint from $K$. At each layer through $n$ set one of the first two bits to one and the other to zero; set all earlier $b_j$ to one and both bits in the $(n+1)$st pair to one. These assignments specify unions of $r$-balls. Toggling just the $b_n$-ball toggles every $c_N$ for $N\ge n+1$, but cannot toggle the limit on $K$. No compact set contains the separated sequence $(b_n)$.

#### The augmented cases.

On a complete discrete base, Cauchy supports converge in Hausdorff distance to a compact (therefore finite) $K$. Its points are isolated, so all supports eventually equal $K$. The raw Cauchy condition at a scale resolving this finite set now gives eventual constancy. If $X$ is not discrete, take distinct $x_i\to x$ and a fixed $w\ne x$ different from all sufficiently large $x_i$. The supports of $\operatorname{Maj}(x,x_i,w)$ tend to $\{x,w\}$, whereas in the raw distance the capacities tend to $\delta_x$: every coarse partition eventually identifies $x$ and $x_i$. The augmented sequence is Cauchy, but $\operatorname{supp}\delta_x=\{x\}$. This works already on a compact convergent-sequence space.

# Continuity of pushforward



**Theorem 2**. *Let $X$ be compact ultrametric and $f:X\to Y$ nonexpanding, with $Y$ ultrametric. With the augmented metrics, $f_*:M(X)\to M(Y)$ is continuous if and only if $f$ is injective or has finite image. It is Lipschitz whenever continuous. For injective $f$ it is nonexpanding.*



Pushforward is always nonexpanding for the raw metrics: the preimage of a union of $r$-balls is a union of $r$-balls. If $f$ is injective, it is a homeomorphism onto its compact image, hence $\operatorname{supp}(f_*c)=f(\operatorname{supp}c)$ by minimality of the support. If the image is finite with diameter $D$ and minimum separation $\eta>0$, source raw distance $<\eta$ gives identical images. Otherwise $D$ bounds the output distance, giving Lipschitz constant $D/\eta$. A constant map is immediate.

Suppose $f$ is not injective and has infinite image. Pick distinct $x,x'$ with $f(x)=f(x')=y$. By compactness take $u_n\to u$ with all $f(u_n)$ distinct and different from $y,v=f(u)$. Choose $w$ with $f(w)\notin\{y,v\}$ and discard any coincident term.

If $v=y$, take $x\ne u$ in this fiber. The capacities $\operatorname{Maj}(x,u_n,w)$ converge in both raw and support metrics to $\operatorname{Maj}(x,u,w)$. The latter pushes to $\delta_y$, while every approximating image still has $f(w)$ in its support.

If $v\ne y$, define $$c=\operatorname{Maj}(x,x',w)\vee\delta_u,\qquad
 c_n=c\vee\operatorname{Maj}(u,u_n,w).$$ The four sites of $c$ are essential. They remain essential in $c_n$: a witness assignment can keep the extra $u_n$ bit zero, so that the added term is absorbed by the $u$ bit. The only possible extra support site is $u_n\to u$. Raw observations also agree eventually, since they then identify $u_n$ and $u$. But $f_*c=\delta_y\vee\delta_v$ ignores $f(w)$, while $f_*c_n$ sees it: set the $y,v$ bits to zero and the $f(u_n)$ bit to one. The support distance is bounded below by the distance from $f(w)$ to $\{y,v\}$. This proves discontinuity.

#### Strong separation does not help.

In binary Cantor space with its prefix metric take $F(s)=00(s_2,s_3,\ldots)$ and $G_a(s)=a s$ for $a=01,10,11$. All four are open contractions, with constants at most $1/2$ and $1/4$, respectively. Their images partition the space into disjoint clopen cylinders; the ordinary open-set condition holds with the whole space as the open set. Nevertheless $F$ has an infinite image and two preimages at every image point, so $F_*$ is discontinuous. In conventions requiring globally injective branches, the original support metric is nonexpanding without a separation hypothesis. Neither statement rules out existence of invariant capacities.

#### A complete functor by keeping the carrier.

Instead of recomputing essential support, use pairs $(c,K)$ with $\operatorname{supp}c\subset K$ compact, the maximum of the raw and carrier Hausdorff distances, and pushforward $(f_*c,f[K])$. This preserves Lipschitz bounds, and is complete on every complete base. Indeed the carriers of a Cauchy sequence converge to compact $K$, and $W=K\cup\bigcup_n K_n$ is compact by Hausdorff convergence. Work on $W$ as in the compact-base proof (its ball partitions are traces of ambient ball partitions). Eventual clopen values depend only on the trace on $K$, since the symmetric difference of two clopens with equal trace is compact and disjoint from $K$, and eventually misses $K_n$. Every clopen of $K$ extends to a clopen of $W$; for two nested traces choose nested extensions by taking a union. The resulting normalized monotone function on $K$-clopens extends by the same neighborhood infimum to a capacity on $K$. Viewed on $X$ by intersection with $K$, it has the required raw limit values. This enlarged space contains $(c,\operatorname{supp}c)$ isometrically; it need not be the completion.

# Related Work

Hubal’ (Hubal’ 2009, 136–37) used a three-point majority with a colliding pair in a different obstruction for the capacity monad. The raw completeness classification builds on this finite mechanism by nesting it through arbitrarily many scales. The generic negative answer for the raw distance and a finite expansion counterexample for the augmented distance are already in (Mazurenko and Zarichnyi 2014); they are not new claims. Theorems <a href="#complete" data-reference-type="ref" data-reference="complete">1</a> and <a href="#push" data-reference-type="ref" data-reference="push">2</a> characterize completeness and compact-base continuity, respectively, and the latter does not assert nonexpansion for all finite-image maps.

# AI Usage

OpenAI Dot developed the completeness criteria, the nested-majority witness, the compact-base map criterion and the separated Cantor example, and checked the original definitions and claims.

# AI Reviewers

An independent OpenAI Dot review checked both original questions, the classification in Theorem <a href="#complete" data-reference-type="ref" data-reference="complete">1</a>, the support jump in Theorem <a href="#push" data-reference-type="ref" data-reference="push">2</a> and the separated Cantor construction. No human or proof-assistant verification is claimed.





Hubal’, O. B. 2009. “Capacity Functor on the Category of Ultrametric Spaces.” *Matematychni Studii* 32 (2): 132–38. <https://matstud.org.ua/texts/2009/32_2/132-138.pdf>.





Mazurenko, Nataliya, and Mykhailo Zarichnyi. 2014. “Idempotent Ultrametric Fractals.” *Visnyk of the Lviv University. Series Mechanics and Mathematics* 79: 111–18. <https://mathvisnyk.lnu.edu.ua/VLUsMath-79/VisnM-79-111.pdf>.




