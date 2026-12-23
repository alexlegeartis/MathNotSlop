# The question

Write $\mathbb T=\mathbb R/\mathbb Z$ and $L_\alpha=\{(t+\mathbb Z,\alpha t+\mathbb Z):t\in\mathbb R\}\subset\mathbb T^2$. Aarts and Oversteegen asked whether the topology of this subspace depends on the irrational slope $\alpha$ (Aarts and Oversteegen 1995, Question 20, p. 10). Bruin restated the question:

> Are two lines with irrational slopes wrapping for ever around the torus be homeomorphic as spaces? *Bruin, Question 4.6 (Bruin 2021), as worded in the author’s manuscript.*

The issue is not the intrinsic topology of a parametrized line: distant time intervals approach one another in the torus.



**Theorem 1**. *For every $\alpha,\beta\in\mathbb R\setminus\mathbb Q$, the spaces $L_\alpha$ and $L_\beta$ are homeomorphic. They are uniformly homeomorphic for their inherited torus metrics if and only if $M(1,\alpha)$ is parallel to $(1,\beta)$ for some $M\in\mathrm{GL}(2,\mathbb Z)$.*



# Proof via first returns

For a homeomorphism $T$ of a metric space and $x$ in its domain, write $M=\{T^n x:n\in\mathbb Z\}$ with the inherited, not the discrete, topology. Its *unit suspension* is $M\times[0,1]$ with $(u,1)$ identified with $(Tu,0)$.



**Lemma 1**. *Let $M,N$ be single orbits of two homeomorphisms $T,S$. Suppose $C\subset M$ and $D\subset N$ are clopen, are visited infinitely often in both time directions, and have conjugate first-return maps under a homeomorphism $h:C\to D$. Then the unit suspensions of $M$ and $N$ are homeomorphic.*





*Proof.* The return time $r(z)=\min\{j>0:T^jz\in C\}$ is locally constant on $C$: membership in each of the first $r(z)$ iterates is a finite list of clopen conditions. The column of levels $(z,i)$ for $0\le i<r(z)$ maps to $T^iz$. These columns partition $M$, since every point has a last visit to $C$ at or before its current time. The subset on which that visit occurred exactly $i$ steps ago is clopen for each $i$, again by its finite itinerary. Thus the column map is a homeomorphism for the topology inherited from $C\times\mathbb Z$.

Gluing a unit interval above each level gives the suspension over $C$ with roof $r$: its points are $[z,t]$, $0\le t\le r(z)$, with $[z,r(z)]=[T^{r(z)}z,0]$. This identification is a homeomorphism. Inside each interval and across an integer seam the local coordinates are the horizontal column coordinate and the elapsed time; at the top seam the horizontal transition is the first-return map. The same description gives a roof $s$ over $D$. Now $$[z,t]\longmapsto
 \left[h(z),\frac{s(h(z))}{r(z)}t\right]$$ respects the top identifications by conjugacy. The coefficients are continuous and positive, and the same formula with $h^{-1}$ gives the continuous inverse. No global bound on either roof is needed. ◻





*Proof of the topological assertion in Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.* Let $T$ and $S$ denote rotation of $\mathbb T$ by $\alpha$ and $\beta$. We use the theorem of Dykstra and Rudolph (Dykstra and Rudolph 2010) that these rotations are nearly continuously Kakutani equivalent. The part needed here is that on invariant full-measure carriers, the inducing sections are relatively clopen and their first-return transformations are conjugate by a homeomorphism on full-measure induced carriers (Springer 2013, chap. 2 and 4). Carrier sets always have their original subspace topologies.

Choose a point $x$ of the first inducing section and its image $y$ under this conjugacy, recurrent to their sections in both directions. All induced iterates may be chosen in the domains of the conjugacy and its inverse: recurrence holds almost everywhere in the positive-measure inducing sections, and removing countably many iterates of exceptional null sets still leaves a conull set. The entire original section orbits $M=\{T^nx:n\in\mathbb Z\}$ and $N=\{S^ny:n\in\mathbb Z\}$ stay in their respective full-system carriers. Their intersections with the inducing sections are therefore clopen in $M$ and $N$. The conjugacy restricts to a homeomorphism between these two intersections: each consists exactly of the forward and backward first returns of the chosen point. Lemma <a href="#tower" data-reference-type="ref" data-reference="tower">1</a> applies.

The suspension of $T$ on the whole circle identifies with $\mathbb T^2$ by $[u,t]\mapsto(t+\mathbb Z,u+\alpha t)$. Restricting to the suspension of $M$ gives precisely the winding through $(0,x)$ *with its subspace topology*: in an open suspension chart of time width less than one this restriction is the product of the orbit subspace with an interval. The same is true at a seam, where the base coordinate changes by $T$. Finally torus translations carry each chosen winding to that through the origin. No single homeomorphism of the two ambient tori is required. ◻



# Which homeomorphisms extend?



*Proof of the uniform assertion in Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.* Since each winding is dense, a uniform homeomorphism extends to the metric completions and gives a torus homeomorphism $F$. Lift it to the plane as $\widetilde F(w)=Mw+b(w)$, where $M\in\mathrm{GL}(2,\mathbb Z)$ is the induced map on the fundamental group and $b$ is periodic and bounded. Put $v=(1,\alpha)$ and choose a nonzero linear functional $\ell$ vanishing on $(1,\beta)$. As $\widetilde F(tv)$ projects into $L_\beta$, the continuous function $t\mapsto\ell(\widetilde F(tv))$ takes values in the countable set $\ell(\mathbb Z^2)$. It is constant. Dividing by $t$ and letting $t\to\infty$ gives $\ell(Mv)=0$. Conversely, the torus automorphism induced by any such $M$ carries one winding onto the other and restricts to a uniform homeomorphism. ◻



# A common orbit type



**Corollary 1**. *Every suspension orbit of an infinite compact metrizable minimal isometry has the same subspace type as $L_\alpha$. In particular this holds for every nonperiodic linear orbit in any finite-dimensional torus.*





*Proof.* Springer’s Theorem 5.8.1 (Springer 2013) gives nearly continuous even Kakutani equivalence of these isometries to the binary odometer. Lemma <a href="#tower" data-reference-type="ref" data-reference="tower">1</a> gives the assertion for one orbit in each suspension. For a minimal isometry $T$, the uniform closure $G$ of its integer powers is a compact abelian group of isometries: Arzelà–Ascoli applies to the powers and their inverses. The action is transitive by minimality and commutes with $T$, so every suspension orbit is a translate of the chosen one. The pushforward of Haar measure has full support and has no atoms on an infinite transitive space, as required in the cited theorem.

For a nonperiodic linear orbit in a torus, rescale time to make one nonzero coordinate frequency equal to one. The discrete return to that coordinate section is a translation, minimal on its compact orbit closure. This closure is infinite, since a finite orbit would give a period for the flow. Apply the first assertion to its suspension. ◻



# Related Work

Bruin (Bruin 2021, Question 4.6) records homeomorphism for slopes with a common continued-fraction tail. Those are exactly the projectively $\mathrm{GL}(2,\mathbb Z)$-equivalent slopes. He also credits De Man for the common subspace type of arc-components of one-dimensional solenoids and contrasts this with Fokkink’s different orbit types for general matchbox manifolds. Our argument uses the topological content of the return equivalence in (Dykstra and Rudolph 2010; Springer 2013); a merely measurable conjugacy would not provide Lemma <a href="#tower" data-reference-type="ref" data-reference="tower">1</a> with a homeomorphism on a clopen section.

# AI Usage

OpenAI Dot’s research agent identified the reduction to nearly continuous Kakutani equivalence, derived the uniform obstruction, and drafted the proof and its extension to minimal isometries.

# AI Reviewers

A separate OpenAI Dot agent checked the inducing sections on invariant carriers, the tower and suspension topologies, the roof rescaling, transitivity, and the uniform obstruction against the cited hypotheses. No human review or Lean formalization is claimed.





Aarts, J. M., and L. G. Oversteegen. 1995. “Matchbox Manifolds.” In *Continua: With the Houston Problem Book*, edited by Howard Cook, William T. Ingram, Krystyna Kuperberg, Andrew Lelek, and Piotr Minc, 170:3–14. Lecture Notes in Pure and Applied Mathematics. Marcel Dekker.





Bruin, Henk. 2021. “An Overview of Unimodal Inverse Limit Spaces.” In *Topological Dynamics and Topological Data Analysis*, 350:1–13. Springer Proceedings in Mathematics and Statistics. Springer. <https://doi.org/10.1007/978-981-16-0174-3_1>.





Dykstra, Andrew, and Daniel J. Rudolph. 2010. “Any Two Irrational Rotations Are Nearly Continuously Kakutani Equivalent.” *Journal d’Analyse Mathématique* 110: 339–84. <https://doi.org/10.1007/s11854-010-0009-0>.





Springer, Bethany Diane. 2013. “Continued Exploration of Nearly Continuous Kakutani Equivalence.” PhD thesis, Colorado State University. <https://doi.org/10.25675/3.022376>.




