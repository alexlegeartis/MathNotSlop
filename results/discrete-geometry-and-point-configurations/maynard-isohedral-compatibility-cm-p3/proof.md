# The conjecture

Two wallpaper groups are isohedrally compatible if a single unmarked tile admits two tilings, each tile-transitive, whose full plane isometry groups are the specified wallpaper groups. In [@maynard02 Table 1 and Section 4], Maynard leaves 15 pairs unresolved and conjectures that all of them are incompatible. Among these is the pair $(p3,cm)$.

::: theorem
**Theorem 1**. *The wallpaper groups $p3$ and $cm$ are isohedrally compatible, contrary to Maynard's conjecture.*
:::

This refutes the universal conjecture, rather than settling the other unresolved entries of the table. The full monohedral all-purpose-tile problem of Grünbaum and Shephard [@gs86], which does not require tile transitivity, is separate.

# An asymmetric tile

Use integer lattice coordinates $(i,j)$ for the physical point $iu+jv$ in the plane, where $u=(1,0)$ and $v=(1/2,\sqrt3/2)$. Write $$\begin{split}
U(i,j)&=\operatorname{conv}\{(i,j),(i+1,j),(i,j+1)\},\\
D(i,j)&=\operatorname{conv}\{(i+1,j),(i,j+1),(i+1,j+1)\}.
\end{split}$$ Take the tile $T$ to be the union of the eight unit triangles $$D(0,1),\ U(0,2),\ D(0,2),\ U(1,0),\
D(1,0),\ U(1,1),\ U(1,2),\ D(1,2).$$ They are edge-connected. Cancelling the internal shared edges gives a single boundary cycle: $$(0,2),(1,1),(1,0),(2,0),(2,1),(1,2),
(2,2),(2,3),(1,3),(0,3)$$ and back to $(0,2)$. This is a simple polygon, since the grid edges meet only at their endpoints and the cycle has no repeated vertex.

The diagram of the eight-triangle tile $T$ is included in the accompanying [PDF](note.pdf). Internal triangle lines are only for verification.

Its top side, obtained by merging the two collinear top unit edges, is the unique maximal side of length 2. Every other side has length 1. An isometry fixing the unmarked polygon must preserve the top side setwise. Reflection across its supporting line and half-turn about its midpoint are impossible because its interior lies strictly on one side of that line. The only remaining nonidentity possibility is reflection in its perpendicular bisector. In integer coordinates this reflection is $(i,j)\mapsto(5-i-j,j)$. It takes the bottom edge from $(1,0)$ to $(2,0)$ to a segment outside $T$. Therefore $T$ has trivial symmetry group.

This observation will identify the full tiling groups without an additional search. Whenever a subgroup of the tiling symmetry group acts transitively on copies of $T$, any symmetry of the tiling agrees with an element of that subgroup on the image of $T$ as a set. Their quotient fixes $T$ and hence is the identity. Thus the subgroup is the entire group.

# The two tilings

#### The group $p3$.

Let $R(i,j)=(-i-j,i)$ be rotation through $120^\circ$ about the origin, and put $$L_3=\mathbb Z(6,0)+\mathbb Z(2,2).$$ This lattice is $R$-invariant, as follows by applying $R$ to each generator. Consider all tiles $\ell+T,\ell+RT,\ell+R^2T$ with $\ell\in L_3$. For a unit triangle at $(i,j)$, write $q=\lfloor j/2\rfloor$. Its unique lattice residue is $(i-2q\bmod 6,j-2q)$ with its original orientation $U$ or $D$. There are $6\cdot2\cdot2=24$ residues. Reducing the three sets of eight triangles gives the table below. The letters A, B, C denote $T,RT,R^2T$, respectively; the first letter in an entry denotes the owner of the $U$ triangle, the second of the $D$ triangle.

::: center
   $j\backslash i$   0    1    2    3    4    5
  ----------------- ---- ---- ---- ---- ---- ----
          0          CC   AA   CB   BB   AA   AA
          1          CA   AB   BC   BB   BC   CC
:::

Each of the 24 residues occurs exactly once, so the tiles cover the plane without overlapping triangle interiors. The lattice $L_3$ and $R$ generate a tile-transitive group with rotational point group of order 3. The lattice is triangular, with equivalent generators $(2,2)$ and $R(2,2)=(-4,2)$ of equal lengths and angle $120^\circ$. Hence the group is $p3$ and is the entire symmetry group by the trivial stabilizer of $T$.

#### The group $cm$.

Move the same tile to $T'=T+(0,1)$. Let $S(i,j)=(i+j,-j)$ be reflection about the physical horizontal axis and set $$L_m=\mathbb Z(2,0)+\mathbb Z(1,4).$$ The lattice is $S$-invariant: its generators go to $(2,0)$ and $3(2,0)-(1,4)$. Take the tiles $\ell+T'$ and $\ell+ST'$ for $\ell\in L_m$. The residue of a unit triangle at $(i,j)$ is $(i-q\bmod2,j-4q)$ with $q=\lfloor j/4\rfloor$. Reducing now gives the following complete table of $2\cdot4\cdot2=16$ unit triangle residues, where A and B denote $T'$ and $ST'$ respectively, again with $U,D$ in that order.

::: center
   $j\backslash i$   0    1
  ----------------- ---- ----
          0          BB   BB
          1          BB   AA
          2          BA   AB
          3          AA   AA
:::

Thus all triangle interiors are covered exactly once. The generated group is transitive on tiles, with one reflection direction and no nontrivial rotations. Its translation lattice is centered rectangular relative to the reflection axis: its primitive horizontal and perpendicular periods are $(2,0)$ and $(-4,8)$ in lattice coordinates, i.e., $(2,0)$ and $(0,4\sqrt3)$ physically. Their rectangular sublattice has index 2; the vector $(1,4)$ in lattice coordinates differs from the physical half-diagonal $(1,2\sqrt3)$ by the horizontal period. Thus the wallpaper group is $cm$, rather than the primitive rectangular $pm$. It too is the full symmetry group by asymmetry of the tile.

The two exact residue tables can be checked either by transforming the three vertices of each triangle or with the accompanying short integer verifier. Neither tiling uses markings or has an unaccounted symmetry. They prove the asserted compatibility of $p3$ and $cm$. $\square$

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the conjecture, searched small polyiamonds for a counterexample, and developed the exact residue and asymmetry proofs of the two full symmetry groups.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified the primary conjecture and table entry, the simple boundary and trivial stabilizer, both complete residue tables by exact integer arithmetic, and the two group identifications.
