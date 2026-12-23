# The question

A flex here preserves edge lengths, facet coplanarities, and combinatorial type, but need not preserve facet shapes. Adrian-Himmelmann, Schulze and Winter asked whether rigidity in this sense is preserved by affine transformations (Adrian-Himmelmann, Schulze, and Winter 2026, Question 4.3, p. 8 of the May 2025 preprint). Their stacking construction and their discussion of Dixon frameworks are antecedents of two ingredients below. Adrian-Himmelmann, Winter and Zhang found first-order sensitivity to linear maps, but distinguished it from actual flexibility (Adrian-Himmelmann, Winter, and Zhang 2026, sec. 8.2).



**Theorem 1**. *There is a flexible convex four-polytope $P$ such that $$L(P)\ \text{is rigid},\qquad
 L(x,y,z,w)=(x+y,y,z,w).$$*



# The polytope and its constraints

In the first three coordinates put $a_i=(1,0,i)$, $b_j=(0,1,j)$ for $i,j=1,2,3$, and set $$Z_A=\sum_i[0,a_i],\quad Z_B=\sum_j[0,b_j],\quad
  Z=Z_A+Z_B,\quad P_0=Z+[0,e_4].$$ The two planar summands are hexagons. To see the facets of $Z$, take a support normal $(u,v,w)$. The sign of $u+iw$ chooses the endpoint of $[0,a_i]$, with a zero contributing the whole segment, and likewise for $v+jw$. There are four hexagon facets, two translates of each summand, and eighteen mixed parallelogram facets. For each $i,j$ the mixed pair has normals $\pm(-i,-j,1)$; the signs of $w$ label the two facets plus and minus.

For every mixed parallelogram $R$, stack one shallow pyramid onto the facet $R+[0,e_4]$ of $P_0$, obtaining $P$. The stacking may be done successively: take each apex just beyond the relative interior of its base and strictly beneath all other facets present at that step. All old edges and $2$-faces survive, and each apex is joined to all eight vertices of its base.

We record the exact consequences for any nearby realization with the same edge lengths, either at $P$ or at $L(P)$. Every old parallelogram remains a planar convex quadrilateral with equal opposite side lengths, so it remains a parallelogram. Across an extruded rectangle the upper and lower directed edges agree, and all extrusion edges have one vector $T$.

For each $i$ and each $w=1,-1$, keep $u=-iw$ and sweep $v$ from $-\infty$ to $+\infty$. The exposed $a_i$-edge crosses one mixed parallelogram at each $v=-jw$, linking its successive copies by the opposite-side relations. It appears at the two ends of the sweep in the two opposite $A$-hexagons. Every $a_i$-edge lies in one of these sweeps. The analogous sweep with $v=-jw$ links the $b_j$-edges. Denote the resulting directed vectors by $A_i^\pm,B_j^\pm$, orienting each to agree with its original generator. In either $A$-hexagon the plus and minus edges are two chains with the same ends, so $$\sum_i A_i^+=\sum_i A_i^-,\qquad
        \sum_j B_j^+=\sum_j B_j^- .$$ Each family’s two triples lie in the same hexagon plane. These vector relations follow from the tracked faces and continue to hold throughout a nearby realization.

If $p$ is a roof apex and $q,q+x,q+y,q+x+y$ are vertices of a parallelogram in its base, then the four roof-edge lengths give $$|p-q-x-y|^2-|p-q-x|^2-|p-q-y|^2+|p-q|^2=2x\cdot y .$$ The mixed roofs therefore fix all $A_i^\pm\cdot B_j^\pm$, as well as all products of $T$ with the $A$- and $B$-vectors.

# A flex before the shear

For $s>0$ close to $1$, replace the generators in the first three coordinates by $$a_i(s)=(\sqrt{1+i^2-s^2i^2},0,si),\qquad
 b_j(s)=(0,\sqrt{1+j^2-j^2/s^2},j/s).$$ This preserves their lengths and all products $a_i(s)\cdot b_j(s)=ij$. The two planar families retain their strict slope orders and the same support-sign description. Keeping $T=e_4$, each mixed extruded facet is congruent to its original base, by its Gram matrix. Carry each roof apex along by a continuous congruence of its base. The strict stacking inequalities persist locally, so the resulting convex motion preserves the combinatorial type and every edge length.

At $s=1$ the derivative of $a_1(s)\cdot a_2(s)$ is $-1$. These two vectors are consecutive in an $A$-chain, so the length between its vertices two steps apart varies. A fixed polytope has only finitely many vertex-to-vertex distances; hence this is a nontrivial flex, even up to unlabelled congruence.

# Rigidity after the shear

At $L(P)$ the cross matrix for either sign is $M_{ij}=1+ij$. Its upper left $2\times2$ minor has determinant $1$, so the pairing of the two hexagon planes remains nondegenerate in every nearby realization with these roof lengths. The row relation of $M$ implies $$A_3^\pm=-A_1^\pm+2A_2^\pm:$$ the difference lies in the $A$-plane and pairs to zero with the $B$-plane. The columns give the same relation for $B$. The three squared lengths now determine the remaining within-family inner product in each triple. Thus the joint Gram matrix of the six vectors of each sign is fixed.

Use an ambient isometry to fix the six plus vectors, and therefore their two planes. The minus triple in each plane is determined up to a plane isometry by its Gram matrix. The chain sum pins a nonzero vector, so the only nearby choice is the identity. The vector $T$ has fixed length and is perpendicular to the span of the plus vectors, a three-space, so $T$ is also fixed near $e_4$. All old edge vectors are now fixed; by connectivity all old vertices are fixed after one translation. A roof apex has fixed distances to the vertices of a fixed three-dimensional base. Only its original location and its reflection through the base can work, and the reflection is not nearby. This proves local rigidity.

There is also a first-order certificate. The linearized opposite-edge difference of a planar parallelogram is in its face plane by coplanarity and perpendicular to its two independent edge vectors by the length derivatives. It is therefore zero. Here the containing facet normals span the normal space of the $2$-face, so their equations give the needed linearized coplanarity. The roof identities, row and column relations, and chain closure then apply to the derivatives. The plus vectors together with $T$ have stationary Gram matrix and span $\mathbb R^4$, so their velocities are one infinitesimal rotation. Subtract it. Each stationary hexagon plane then contains a minus triple with stationary Gram matrix and stationary nonzero sum, leaving no in-plane rotation. All old vertex velocities now vanish up to translation, and each apex velocity is killed by its four-dimensional family of roof-edge directions.

This answers the question on actual rigidity. It does not assert an example in dimension three or address generic projective rigidity.

# AI Usage

OpenAI Dot developed the two-hexagon construction, the extrusion and stacking that preserve the parallelogram constraints, the explicit flex and shear, and the exact rigidity proof.

# AI Reviewers

An independent OpenAI review checked the source question and the distinction from first-order flexibility, the support sweeps and preservation of old faces, and the cross Gram, closure, and apex arguments. No numerical rigidity test or formal verification is used.





Adrian-Himmelmann, Matthias, Bernd Schulze, and Martin Winter. 2026. “Rigidity of Polytopes with Edge Length and Coplanarity Constraints.” *International Mathematics Research Notices* 2026 (7): rnag055. <https://doi.org/10.1093/imrn/rnag055>.





Adrian-Himmelmann, Matthias, Martin Winter, and Zhen Zhang. 2026. “Deformations and Second-Order Rigidity of Polytopes.” <https://arxiv.org/html/2607.09252v1#S8.SS2>.




