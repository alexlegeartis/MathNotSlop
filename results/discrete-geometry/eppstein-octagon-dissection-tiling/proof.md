# Two pieces per octagon are optimal in dissection tilings (1997)

David Eppstein’s Geometry Junkyard asked in 1997 whether dissections of several regular octagons could tile the plane using fewer than two pieces per polygon on average. We prove that two is the sharp lower bound for polygonal dissections with the prescribed relative piece densities. A piecewise linear potential on sector angles controls the increase in total score under cutting by Euler’s formula, whereas every tiling vertex has nonnegative score. The lower bound holds for every convex source polygon whose angles are at least $5\pi/7$. We include an explicit periodic two-piece octagon construction, and deduce that the heptagon infimum is also two using Eppstein’s earlier upper construction.

**Original question:** Eppstein wrote: I have been unable to find any dissection tiling of multiple octagons using fewer than two pieces/polygon.

[Primary source](https://ics.uci.edu/~eppstein/junkyard/distile/#8).

## Setting and statement

The dissection-tiling model in (Eppstein 1997) permits different dissections of different copies of a regular polygon. The resulting pieces are required to cover the plane with relative densities proportional to their areas; thus each labelled source piece has equal count intensity. If $N$ copies of an area-$A$ polygon are cut into a total of $K$ pieces, each label has count intensity $1/(NA)$. Coincident shapes from different labels are counted with their multiplicities. Pieces here are positive-area polygons with connected interiors; holes, if present, cause no difficulty.

We prove $K\ge 2N$ for regular octagons, even if the resulting tiling is aperiodic, uses reflections, or is not edge-to-edge. A two-piece construction attains the bound. More generally the same lower bound holds for a finite collection of convex source polygons with every corner angle at least $5\pi/7$.

## An angular potential

Measure angles in units of $\pi$. For $0\le x\le1$ set $$D(x)=\begin{cases}
 0,&0\le x\le4/7,\\
 7x-4,&4/7\le x\le5/7,\\
 1,&5/7\le x\le1,
 \end{cases}
 \qquad f(x)=x-D(x).$$ Extend by $f(2-x)=-f(x)$. In particular $f(1)=0$, $f(x)\le x$ for $0\le x\le2$, and $x-f(x)\le1$ for $0\le x\le1$. If $u+v\le1$, then $D(u+v)\ge D(u)+D(v)$: at most one summand has positive $D$, and $D$ is nondecreasing. Hence $f$ is subadditive on such pairs.

##### Vertex inequality.

If $d\ge2$ positive sector angles $x_i$ sum to $2$, then $$0\le\sum_{i=1}^{d} f(x_i)\le d-2. \tag{1}$$ For $d=2$ this is antisymmetry. If $d=3$ and an angle exceeds $1$, write the sum as $f(u)+f(v)-f(u+v)$ with $u+v<1$. Subadditivity gives the lower bound and $u+v-f(u+v)\le1$ the upper bound. Otherwise all three angles are nonreflex. We show $1\le D(x_1)+D(x_2)+D(x_3)\le2$. If all are at most $5/7$, all are at least $4/7$, so their $D$-sum is $7\cdot2-12=2$. If two are at least $5/7$, the third is at most $4/7$, again giving $2$. In the remaining case exactly one angle $c$ is at least $5/7$. Its $D$-value is $1$. If one of the other values vanishes the sum is at most $2$; otherwise those two angles are both in the linear interval, giving $1+7(2-c)-8=7-7c\le2$. This proves (1) for $d=3$. For $d\ge4$, merge the two smallest sectors, whose sum is at most $4/d\le1$. Subadditivity means the new score sum is no larger; induction establishes the lower bound. The upper bound follows directly from $\sum f(x_i)\le\sum x_i=2\le d-2$.

##### Boundary splitting.

If a convex angle $\beta\le1$ is split into $m\ge1$ positive sectors, then $$\sum_{i=1}^m f(x_i)-f(\beta)\le m-1. \tag{2}$$ This is immediate for $m=1$; otherwise the left side is at most $\beta-f(\beta)\le1\le m-1$.

Write $\Phi(Q)$ for the sum of the $f$-scores of the corners of a polygonal piece, with the angles taken inside the piece. Straight subdivisions have zero score, and isometries preserve it. For a convex polygon all of whose angles are at least $5\pi/7$, the angle sum gives $\Phi=-2$. In particular this applies to every regular $n$-gon with $n\ge7$.

## Cutting and tiling

Dissect one such source polygon into $k$ connected-interior pieces. The planar graph of the outer boundary and all cut edges, subdivided at every incidence, has $V$ vertices, $E$ edges and $c\ge1$ connected components. It has exactly $k+1$ complementary faces, including the exterior, so $E-V=k-c$. At each interior vertex of degree $d$, (1) bounds the added score by $d-2$. At an exterior-boundary vertex of degree $d$, the $d-1$ interior sectors split its source angle (straight at an inserted vertex), so (2) gives the same bound on the increase. Therefore $$\sum_{\text{pieces }Q}\Phi(Q)
 \le -2+\sum_v(\deg v-2)
 =-2+2(k-c)\le2(k-2). \tag{3}$$ This calculation also accommodates holes and T-junctions. Redundant dangling edges need not be included.

At every vertex of a tiling by the pieces, refine the boundaries into a common subdivision. Their interior sector angles sum to $2$, so the total score is nonnegative by (1). To pass to a nonperiodic tiling, sum $\Phi$ over tiles wholly contained in a disk of radius $R$. All types come from a finite list with uniformly bounded diameters, positive minimum area and a uniform bound on their corner counts. Only $O(R)$ tiles can meet a shell of fixed width around the disk boundary, since their interiors are disjoint and they lie in a slightly larger shell. Away from the shell all incident tiles at each vertex are included. Consequently the sum of their scores is at least $-O(R)$. Artificial straight vertices contribute zero.

Dividing by $\pi R^2$ and using equal count intensities, we obtain $\sum_{\rm labels}\Phi(Q)\ge0$. Summing (3) over the $N$ sources gives $$0\le \sum_{\rm labels}\Phi(Q)\le2(K-2N),$$ and hence $K/N\ge2$.

## The sharp octagon construction

Eppstein mentions the two-piece rhombus-cut idea. We give explicit geometry and a periodic tiling verification. Let $$a=(1,0),\quad b=(s,s),\quad c=(0,1),\quad d=(-s,s),
 \qquad s=1/\sqrt2,\quad L=1+\sqrt2.$$ The regular unit-edge octagon has successive edge vectors $a,b,c,d,-a,-b,-c,-d$ beginning at the origin. Remove its corner rhombus with cyclic vertices $0,c,c+d,d$, leaving the simple polygon $H$ with edge word $a,b,c,d,-a,-b,-d,-c$. The removed rhombus is congruent to that spanned by $a,b$. Attach this latter copy above the full topmost horizontal edge of $H$, running from $b+c+d$ to $a+b+c+d$. Its interior is above $H$. The combined polygon $P$ has boundary word $$a,b,c,d,b,-a,-b,-b,-d,-c.$$ View this as $ABC\overline A\,\overline B\,\overline C$, where $A=a$, $B=b$, $C=(c,d,b)$, and a bar reverses and negates a path. Opposite paths are translates with opposite orientations, by the vectors $$t_1=2b+c+d=(s,L+s),\quad t_2=b+c+d-a=(-1,L),
 \quad t_2-t_1.$$ For the lattice $\Lambda=\mathbb Zt_1+\mathbb Zt_2$, the determinant is $sL+L+s=2L=|P|$. The locally finite periodic multiplicity $$m(x)=\sum_{\lambda\in\Lambda}{\bf1}_P(x-\lambda)$$ has distributional gradient zero: opposite boundary paths have the same location and opposite outer normals on the lattice quotient, so their boundary fluxes cancel by the divergence formula. Thus $m$ is constant a.e. Its average on a fundamental cell is $|P|/\det\Lambda=1$. Local finiteness and closedness imply that the translates cover the plane, while $m=1$ a.e. rules out overlap of interiors. Cutting every copy of $P$ along the attachment edge gives the required equal-frequency tiling by the two original pieces.

## Related Work

The single-octagon-to-monotile two-piece result was known (see also (Sloane and Theobald 2023, Remark 1.6)); our lower bound concerns the more flexible average over many independent dissections. For regular heptagons, Eppstein’s current section [Heptagons and Nonagons](https://ics.uci.edu/~eppstein/junkyard/distile/#9) credits a December 1995 construction approaching two pieces per polygon. Together with our lower bound this gives sharp infimum two, with no assertion of attainment. Neither the general curved-cut case nor the exact optimum for larger regular polygons is claimed here.

## AI Usage

OpenAI Dot developed the angular potential, Euler accounting, boundary-density argument and explicit lattice verification; it checked the original archived primary and current related literature. The proof is AI-generated, with no claim of formal verification.

## AI Reviewers

Independent OpenAI Dot agents checked the archived 1997 source, every local inequality, the planar Euler and density argument, the exact opposite-path pairing, lattice determinant, and distributional tiling certificate. The independent priority check confirmed the prior single-polygon result and the distinct averaged question.

[References](refs.bib) · [LaTeX source](note.tex).
