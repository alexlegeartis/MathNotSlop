# No exact amalgamation for finite rational Banach actions (2017)

Alexey Kravatskiy · SLOP: Solving Small and Large Open Problems

**Theorem.** The class of finitely presented rational actions in [Doucha's Question 4.3](https://arxiv.org/pdf/1612.09448v3#page=19) does not have the amalgamation property. Two actions of the group $C_2$ of order two, each with three basis labels and agreeing over the trivial common group, suffice.

Doucha's action space $E_{F,I}$ has basis $e_{g,i}$ for $g\in F$ and $i\in I$. The action is $h e_{g,i}=e_{hg,i}$. Embeddings arise from group and label injections and must preserve the norm.

## Dual balls

Put $P=[-1,1]^3$, and for $-1\le z\le1$ write $a_z=(1,1,z)$ and $b_z=(-1,1,z)$. These two edges of $P$ and their negatives are all disjoint.

Let $R_1$ be the convex hull of $(a_z,b_{z/2})$ and $(b_z,0)$, for $z=\pm1$, together with the swaps of these pairs and their simultaneous negatives. Let $R_2$ be obtained by exchanging $a$ and $b$. These are centrally symmetric rational polytopes invariant under swapping blocks. Both projections are $P$. To see full dimension for $R_1$, the pairs $(b_{\pm1},0)$ and their swaps span a copy in either block of the plane spanned by the $b_z$; the graph pairs and their swaps supply the missing $a_z$ direction in both blocks. The same argument applies to $R_2$.

The only generators of $R_1$ whose first block is on the edge $(1,1,z)$ are $(a_z,b_{z/2})$. Because this edge is a face of $P$, a pair with first block on this edge can use no other generators in a convex combination. The corresponding statement holds for $R_2$ at the edge $(-1,1,z)$. Thus
$$
(a_z,u)\in R_1 \Longrightarrow u=b_{z/2},
\qquad (b_z,u)\in R_2\Longrightarrow u=a_{z/2}.
$$

Give the two copies of $E_{C_2,I}$ the norms with dual balls $R_1,R_2$. They are invariant under the involution and restrict to the same norm with dual ball $P$ on the identity block. They belong to the specified class: use as a finite presentation the rational vertices of each primal unit ball, zero, all prescribed basis vectors and identity-block basis differences, and their images under signs and the group. Record each element's norm. The values are rational because the dual balls have rational vertices. The recorded unit-ball vertices recover the whole ball by convex hull.

## The obstruction

Suppose these actions had an isometric equivariant amalgam with their common three-dimensional space identified. Let $r,s$ be the two involutions in the ambient group. By Hahn–Banach, there is a dual unit functional $\varphi$ on the ambient space restricting to $a_1$ on the common block. Let $u_g$ record the three values of $\varphi$ on that block after applying $g$. Applying $\varphi$ to the corresponding translates of the two six-dimensional spaces gives
$$
(u_g,u_{gr})\in R_1,\qquad (u_g,u_{gs})\in R_2.
$$
Thus $u_1=a_1$, $u_r=b_{1/2}$, and $u_{(rs)^n}=a_{4^{-n}}$ for every $n\ge0$. A finite order $m$ of $rs$ would imply $a_1=a_{4^{-m}}$, which is impossible.

This rules out any finite ambient group, whether or not it is abelian. It also rules out the earlier finite-abelian version in Proposition 4.4 of arXiv:1612.09448v1–v2. It does not rule out universal representations constructed by other means.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the example, check references, and prepare the manuscript.
