# Original question

In B11 of *Unsolved Problems in Geometry* (Croft, Falconer, and Guy 1991, 61), Croft, Falconer and Guy bound every internal dihedral angle of a convex polyhedron by $\alpha<\pi$. They ask about the largest possible numbers of faces, edges and vertices, ending with:

> “In particular at what rate do these numbers tend to infinity as $\alpha$ approaches $\pi$?” *Croft, Falconer and Guy, [B11, p. 61 (1991)](https://doi.org/10.1007/978-1-4612-0963-8_3)*

# Result and proof



**Theorem 1**. *For every even integer $m\ge4$, there is a bounded convex three-polytope with $2m$ vertices, $3m$ edges and $m+2$ faces in which all internal dihedral angles lie in $[\pi/3,2\pi/3]$. In particular all three suprema are infinite for every $\alpha\in[2\pi/3,\pi)$.*



Put $h=1/\sqrt3$, $\delta=\pi/m$, and $p_i=(\cos(2i\delta),\sin(2i\delta))$ for $i$ modulo $m$. Define lifted equatorial labels $E_i=(p_i,(-1)^i h)$ and two apices $N=(0,0,H)$, $S=(0,0,-H)$. Let $Q=\mathrm{conv}(N,S,E_0,\dots,E_{m-1})$. Choose any $$H>\frac{h(1+1/\sin\delta)}
                 {1-\cos(3\delta)/\cos\delta}.$$ The bound is positive and finite for $m\ge4$. $Q$ is full-dimensional (the projections of the $E_i$ span the plane and $N,S$ differ vertically), and the origin is a positive convex combination of all vertices (the $E_i$ average to zero, as do the apices), hence is interior.

## Verifying the facet list

For each adjacent pair $p_i,p_{i+1}$ use an orthonormal horizontal frame $u_i,v_i$, with $u_i$ the unit ray at the angular bisector; then $u_i\cdot p_i=u_i\cdot p_{i+1}=\cos\delta$ and their $v_i$-coordinates are $\pm\sin\delta$. Choose $b_i=\pm h/\sin\delta$ so $b_i(v_i\cdot p_i)=(-1)^i h$ and $b_i(v_i\cdot p_{i+1})=(-1)^{i+1}h$. The plane through $N,E_i,E_{i+1}$ is $$z=H\left(1-\frac{u_i\cdot p}{\cos\delta}\right)+b_i(v_i\cdot p).$$ For $j\notin\{i,i+1\}$, $u_i\cdot p_j\le\cos(3\delta)$ since their shortest angular distance to the bisector is at least $3\delta$. Thus at $p_j$, this plane is strictly above $E_j$: its height minus the height of $E_j$ is at least $H(1-\cos(3\delta)/\cos\delta)-h/\sin\delta-h>0$. The lower apex is strictly below as well. Replacing $H$ by $-H$ gives the plane through $S,E_i,E_{i+1}$, strictly below all other labels. The listed triples are affinely independent, so each is the exact vertex set of a triangular facet. All $m+2$ labels are vertices, as each occurs as a corner of one of these exposed triangles. Euler’s formula and $3F\le2E$ give $F\le2V-4=2m$, so the $2m$ displayed facets are all of them. In particular edges are exactly $N E_i, S E_i,E_iE_{i+1}$, and $Q$ has $3m$ edges.

## Pass to the polar and verify all dihedrals

Take $P=Q^\circ=\{x:v\cdot x\le1\text{ for all vertices }v\text{ of }Q\}$, bounded with nonempty interior by $0\in\mathrm{int}\,Q$. Polarity reverses the face lattice, so $P$ has the claimed counts. The two outward normals of any adjacent facets of $P$ are the normalized vectors at the endpoints of the corresponding edge of $Q$. The normalized apex vectors are $\pm e_z$; the normalized lifted ring vectors are $(\sqrt3\,p_i/2,(-1)^i/2)$. The dot products for the apex–ring edges are $\pm1/2$, and the dot products for the ring edges are $(3\cos(2\delta)-1)/4$, in $[-1/4,1/2)$ because $m\ge4$. Thus every angle between outward normals is in $[\pi/3,2\pi/3]$, and so is its supplement, the interior dihedral angle. Only the normals of adjacent facets enter the bound. At least one apex–ring edge gives equality at the upper internal bound.

# Related Work

Croft, Falconer and Guy (Croft, Falconer, and Guy 1991, B11, p. 61) cite Melzak (Melzak 1968, Problem 3, p. 490), who instead defines the angle as the angle between outward normals. He asks for largest counts under an upper exterior bound, and for smallest counts under a lower exterior bound. In contrast, the CFG question considered here asks for largest counts under an upper *internal* bound, equivalent to a lower exterior bound. Our result answers their separate question about the regime $\alpha\to\pi$; it gives neither a smallest unboundedness threshold nor the counts for every $\alpha<2\pi/3$, and does not solve Melzak’s literal alternatives.

The classical classification of Euclidean nonobtuse polytopes (Vinberg 1971, introduction) concerns a smaller angle range. The use of the Gauss map to study sharp dihedrals also appears in recent polyhedral realization work (Eppstein 2021, sec. 3.2), under different hypotheses on the faces. The construction here makes no assumptions on face shapes. Targeted searches for this exact bound and construction, including recent literature, did not identify an earlier match; we make no priority assertion.

# AI Usage

OpenAI Dot developed the alternating-height bipyramid, proved its exact facet list and angle bounds after polarity, and checked the difference between the two historical formulations.

# AI Reviewers

An independent OpenAI reviewer verified the source convention, strict supporting-plane inequalities, face counts, and all polar dihedral bounds. No formal verification was used.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. “Polygons, Polyhedra, and Polytopes.” In *Unsolved Problems in Geometry*, 48–78. Springer.





Eppstein, David. 2021. “On Polyhedral Realization with Isosceles Triangles.” *Graphs and Combinatorics* 37: 1247–69.





Melzak, Z. A. 1968. “More Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 11 (3): 489–94. <https://doi.org/10.4153/CMB-1968-058-0>.





Vinberg, E. B. 1971. “Discrete Linear Groups Generated by Reflections.” *Mathematics of the USSR-Izvestiya* 5 (5): 1083–1119.




