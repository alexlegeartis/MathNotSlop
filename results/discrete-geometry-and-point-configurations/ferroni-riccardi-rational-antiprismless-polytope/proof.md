# The question

For a polytope $P$, the interval poset of its face lattice is the poset
of face intervals ordered by inclusion, with a formal bottom element. In
[@ferroniriccardi25 Section 5.1, p. 12 of the preprint], Ferroni and
Riccardi discuss Lindström's 1971 question on whether interval posets of
face lattices are again polytopal. They credit its negative solution by
Dobbins [@dobbins17] and expressly leave open the rational case: whether
face posets of rational polytopes are closed under taking interval
posets. Our result treats precisely this rational follow-up, not their
subsequent numbered Question 5.1 about toric varieties.

::: theorem
**Theorem 1**. *There exists a convex polytope with rational vertex
coordinates whose face-lattice interval poset is not the face lattice of
any real convex polytope.*
:::

# The obstruction and rational realization

Recall the following ingredients. Dobbins [@dobbins17 Theorem 3.2]
proves that a combinatorial polytope admits an interval polytope if and
only if it admits a balanced pair of realizations. Two centered,
combinatorially equivalent polytopes are balanced if the relative
interior of the normal cone at a face of the first meets the relative
interior of a face of the second exactly for the corresponding face
inclusions.

The explicit polygon $G$ in [@dobbins17 Lemma 3.6] has the twelve
vertices, listed cyclically, $$\begin{gathered}
 (8,5),(7,7),(5,8),(-5,8),(-7,7),(-8,5),\\
 (-8,-5),(-7,-7),(-5,-8),(5,-8),(7,-7),(8,-5).
\end{gathered}$$ No two projective copies of $G$ form a balanced pair.
Furthermore, if two polytopes are balanced, every pair of corresponding
faces admits projectively equivalent copies which are balanced
[@dobbins17 Lemma 3.8]. Thus a polytope all of whose realizations
contain a specified face projectively equivalent to $G$ cannot have a
polytopal interval poset. Dobbins used an algebraic stamp construction
to produce a four-dimensional counterexample to the unrestricted
question; rationality is not asserted by that result.

For the rational follow-up, we instead use the field-preserving
extension mechanism of Adiprasito--Ziegler [@adiprasitoziegler12
Appendix, Corollary A.5.4]. Each finite rational point configuration in
homogeneous affine dimension $d\ge3$ extends to a projectively unique
configuration admitting a rational realization: use the field
$F=\mathbb Q$ in their statement. Their proof of Theorem A.5.1
explicitly notes that both the subdirect cone and Lawrence extension
preserve realization over the chosen field.

We recall the precise application of these operations from
Adiprasito--Padrol [@adiprasitopadrol16 Section U, Lemma U.7 and
Corollary U.8]. A *weak projective triple* consists of a polytope $P$, a
subset $Q$ of its vertices framing $P$, and a point configuration $R$
such that $Q\cup R$ is projectively unique and a subset of $R$ spans a
hyperplane disjoint from $P$. Its subdirect cone is a projectively
unique polytope--point configuration with a face projectively equivalent
to $P$. The Lawrence extension then yields a projectively unique
polytope containing that face. For rational input one may choose a
rational cone apex and rational cutting hyperplane: the base vertices
are intersections of rational lines with that hyperplane. In the
Lawrence step add one new coordinate per lifted auxiliary point $r_i$,
using $(r_i,e_i)$ and $(r_i,2e_i)$ and retaining the existing polytope
vertices with new coordinates zero. These are rational operations, as
stated in [@adiprasitoziegler12]. Projective uniqueness here refers to
the labeled combinatorial face and incidence data.

# Proof

Let $P=\operatorname{conv}((G,0)\cup\{(0,0,1)\})\subset\mathbb R^3$ be
the rational pyramid over the forbidden polygon. Add to its vertex set
three noncollinear rational points $(0,0,2),(1,0,2),(0,1,2)$ spanning
the plane $z=2$, disjoint from $P$. Apply the rational configuration
extension of [@adiprasitoziegler12 Corollary A.5.4], and pass to a
rational realization of the resulting labeled projectively unique
configuration. Write $Q$ for the points corresponding to the vertices of
$P$, $P'=\operatorname{conv}(Q)$, and $R$ for all other points.

Projective uniqueness preserves the labeled pyramid and its base, so
$P'$ is projectively equivalent to $P$. It also preserves the hyperplane
disjointness from the pyramid: the three additional points span a plane
whose induced oriented incidence puts all vertices of $P'$ on one strict
side. Consequently $(P',Q,R)$ is a rational weak projective triple; all
vertices $Q$ automatically frame $P'$.

The rational subdirect cone and Lawrence extension from the preceding
section produce a rational projectively unique polytope $W$ containing a
face projectively equivalent to $P'$. In particular it contains the
distinguished face $F$ projectively equivalent to $G$. Every realization
of the combinatorial type of $W$ has, at this face label, a projective
copy of $G$.

If the interval poset of $W$ were polytopal over $\mathbb R$, Dobbins's
Theorem 3.2 would furnish a balanced pair of realizations $W_1,W_2$ of
$W$. Their corresponding distinguished faces are projective copies of
$G$. Lemma 3.8 of that work implies that some projective copies of those
faces form a balanced pair, contradicting Lemma 3.6. Therefore the
interval poset is not real-polytopal. $\square$

# Scope and attribution

This is a proof via reduction, using the 2017 obstruction and the
earlier projective-uniqueness machinery with its field-preserving form.
We do not claim a rational counterexample in dimension four, a new
solution to Lindström's unrestricted question, or a resolution of the
toric-variety question. Targeted searches for the exact 2025 rational
follow-up found no matching later result.
