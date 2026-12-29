# A cube with one vertex truncated is stabilizable (1986)

## Exact source and scope

Alan H. Schoen, “A defect-correction algorithm for minimizing the volume of a simple polyhedron which circumscribes a sphere”, Proceedings of the Second Annual Symposium on Computational Geometry (SCG '86), ACM, 1986, pp. 159–168, DOI 10.1145/10515.10533, https://doi.org/10.1145/10515.10533. Direct author-hosted PDF https://schoengeometry.com/a-poly-media/roundestpolyhedra.pdf#page=2 (printed p. 160). Source uses the two Lindelöf conditions: all facets tangent to the sphere, and the tangency point of every facet is its centroid. Stabilizability is existence of such an adjusted realization of the combinatorial type, not dynamical stability or assertion of a local or global volume minimum. The second separately written conjecture on p.160 reads: “The simple 7-polyhedron derived from the cube by truncating one vertex is stabilizable.”

We prove exactly this assertion. The other neighboring conjectures (six-, eight-facet types) are not claimed. Neither uniqueness nor minimal volume, nor stability of an iterative algorithm, is asserted. The truncation is a combinatorial truncation of one vertex; no Archimedean symmetry or equal edges are required.

## Theorem

There is a convex simple polyhedron with seven facets, combinatorially a cube with one vertex truncated, circumscribed about the Euclidean unit ball in R³, such that each of its seven facets meets the ball at its own centroid.

## Proof

### 1. A two-parameter family

In the horizontal plane R² take the unit vectors u_1,u_2,u_3 with planar angles 0, 2π/3, 4π/3, respectively. Their sum is zero. For x∈R² put t_i = u_i·x. The map x↦(t_1,t_2,t_3) is a linear isomorphism onto the plane t_1+t_2+t_3=0: its kernel is zero since two of the u_i are linearly independent. Write z for the vertical coordinate.

Let a,b>0, A=√(1+a²), B=√(1+b²). Consider the seven half-spaces
\[
 P=\{(x,z):t_i+az\le A,\ -t_i-bz\le B\quad(i=1,2,3),\quad z\le1\}.
\]
Denote the positive and negative side supporting planes by A_i and B_i, respectively, and the top plane by H. The seven outward unit normals are (u_i,a)/A, (-u_i,-b)/B, and e_z. In particular P contains the unit ball. The point of tangency for each plane is its outward unit normal, viewed as a point of the sphere. All seven normals are distinct. Hence at each of these tangency points the other six inequalities are strict, by the strict inequality between the scalar product of distinct unit vectors and 1. Thus all seven planes really define facets and their contact points are in the relative interiors.

First ignore the top cap. At height z, write L=B+bz and U=A-az. The horizontal section in t-coordinates is precisely
\[
 -L\le t_i\le U,\qquad t_1+t_2+t_3=0.
\]
It is nonempty exactly when both L and U are nonnegative: necessity follows by summing either all lower or all upper bounds, and sufficiency from the zero triple. Define the four heights
\[
 z_0=-B/b,\qquad z_1=(A-2B)/(a+2b),\qquad
 z_2=(2A-B)/(2a+b),\qquad z_3=A/a.
\]
The ratio U/L decreases continuously from ∞ to 0 on (z_0,z_3). It equals 2 at z_1 and 1/2 at z_2, so z_0<z_1<z_2<z_3. In particular L+U>0 throughout the section range, including the endpoints.

The uncapped region is a bounded full-dimensional polyhedron (z lies in a bounded interval and all t_i are bounded). Its vertices are the intersections of the following plane triples: all B_i at z_0, one A_i and the other two B_j,B_k at z_1, one B_i and the other two A_j,A_k at z_2, and all A_i at z_3. Indeed any vertex has at least three independent active constraints. No opposite pair A_i,B_i can simultaneously be active since L+U>0; hence a vertex must have exactly one plane from each pair. The eight choices solve the linear equations uniquely (sum-zero fixes the height in each case), and substitution shows feasibility; the heights and active choices of the mixed configurations are exactly those stated. The eight vertices are simple, with the combinatorics of the cube with opposite facet pairs A_i,B_i. More formally, each active pair of distinct indices defines the edge between the two vertices obtained by changing the third index, since their common intersection with the bounded polyhedron is a segment (and only those two vertices belong to it). Each facet is consequently a quadrilateral, with cube incidence.

We will choose parameters satisfying
\[
 z_2<1<z_3.
\]
The cap then cuts off just the all-positive vertex and crosses exactly the three edges joining it to the mixed vertices at z_2. The new vertices are simple, where H meets two distinct A_i. The incidence changes by truncation of this one vertex: the three adjacent quadrilaterals become pentagons, the three opposite quadrilaterals are unaltered, and a triangular cap is added. There are ten vertices and seven facets.

### 2. Two centroid equations

Rotation by 2π/3 permutes the three u_i and therefore the positive and negative plane triples. Reflection in the vertical plane through u_i fixes each facet of class i, and interchanges the other indices. The top facet's centroid is (0,1) by rotation, already its tangency point. Each side-facet centroid lies by reflection in the vertical plane through the corresponding u_i. In its own supporting plane a point in this reflection plane is determined uniquely by its height. Thus it suffices to check heights of the two representative centroids: a/A for A_i, and -b/B for B_i. Symmetry gives the other four.

On A_i put t_i=U, take the coordinate t=t_j for a remaining index, and write t_k=-U-t. The permitted t interval is [max(-L,-2U), min(U,L-U)]. Its length as a function of z is zero from z_0 to z_1, then 2L-U from z_1 to z_2, then 3U from z_2 to 1. On B_i put t_i=-L; now t_k=L-t and the permitted t interval is [max(-L,L-U),min(U,2L)]. Its length is 3L from z_0 to z_1, then 2U-L from z_1 to z_2, and zero thereafter. These length formulas follow by comparing U and 2L, then L and 2U. The coordinates (t,z) on each side plane are affine, with constant positive area Jacobian. Its value cancels when computing the centroid height as the ratio of the first moment of length to total length.

The B_i length profile has a triangular graph over [z_0,z_2], with peak at z_1 and zero at endpoints. The height of its centroid is consequently (z_0+z_1+z_2)/3. For A_i the successive lengths at z_1,z_2,1 are 0,w_2,w_1, where
\[
 w_2=3(A-az_2),\qquad w_1=3(A-a).
\]
The area integrals and first-moment integrals of these two linear pieces are respectively
\[
\begin{aligned}
 d_1&=(z_2-z_1)w_2/2,& d_2&=(1-z_2)(w_2+w_1)/2,\\
 m_1&=d_1(z_1+2z_2)/3,&
 m_2&=(1-z_2)\{w_2(2z_2+1)+w_1(z_2+2)\}/6.
\end{aligned}
\]
For example, the last expression comes from ∫z w(z) dz for the affine function with endpoints (z_2,w_2),(1,w_1); integrating its two barycentric basis functions gives the displayed coefficients. Since d_1+d_2>0, the positive facet has centroid height (m_1+m_2)/(d_1+d_2). Therefore the two equations to solve are
\[
 F=m_1+m_2-\frac aA(d_1+d_2)=0,\qquad
 G=z_0+z_1+z_2+3\frac bB=0.
\]

### 3. Exact existence certificate

Use rational parameters
\[
 a=\frac{2r}{1-r^2},\quad A=\frac{1+r^2}{1-r^2},\qquad
 b=\frac{2s}{1-s^2},\quad B=\frac{1+s^2}{1-s^2}.
\]
These satisfy A²-a²=B²-b²=1 exactly, with all four positive on the rectangle
\[
 R=[191/1000,193/1000]\times[337/1000,340/1000].
\]
The following finite rational inequalities establish continuity and boundary signs uniformly, not merely at sample points.

We specify the arithmetic certificate completely. A constant is a singleton closed interval. For rational intervals [l,h],[l',h'], addition produces [l+l',h+h']; negation produces [-h,-l]; multiplication produces the interval whose endpoints are the minimum and maximum of (ll',lh',hl',hh'); division is multiplication by the reciprocal interval [1/h',1/l'] when 0∉[l',h']. Evaluate all the displayed formulas in their given order: first a,A,b,B with r² and s² interpreted as interval products r·r and s·s, then z_0,z_1,z_2,z_3, then w_2,w_1, d_1,d_2, m_1,m_2, then F,G. Use the expressions as displayed, with no algebraic cancellation or equivalent rearrangement needed. Induction on the elementary operations shows each output interval encloses every actual value on its input rectangle.

For the whole rectangle R the following are outward-rounded enclosures (all entries in the two numeric columns are the respective integer lower and upper bounds after multiplying the interval by 10^6):
\[
\begin{array}{c|r|r}
 &\text{lower}&\text{upper}\\\hline
 z_0&-1658994&-1633849\\
 z_1&-754820&-740236\\
 z_2&566626&578468\\
 z_3&2683043&2717478\\
 w_1&2024370&2042751\\
 w_2&2531390&2558202\\
 d_1&1654090&1705409\\
 d_2&960200&996967
\end{array}
\]
Here and below the lower bound is the floor of 10^6 times the exact rational interval's lower endpoint, and the upper bound is the ceiling of 10^6 times its upper endpoint. The table proves z_2<1<z_3 throughout R, positive areas, and no zero denominator; alternatively these denominator signs follow directly from 0<r,s<1.

For the boundary table, split the varying coordinate on each of the four sides into 16 equal closed intervals. For a varying coordinate in [c,d], interval j is exactly [c+(d-c)j/16,c+(d-c)(j+1)/16] for j=0,...,15. Use the same elementary interval formulas on each rectangle pairing this varying interval with the fixed singleton coordinate. Take the minimum of the sixteen lower endpoints and the maximum of the sixteen upper endpoints and round outward as above. Exact rational arithmetic gives
\[
\begin{array}{c|c|r|r}
\text{side}&\text{residual}&\text{lower}&\text{upper}\\\hline
 r=191/1000 &F&1473&6558\\
 r=193/1000 &F&-7057&-1934\\
 s=337/1000 &G&-9682&-7842\\
 s=340/1000 &G&9529&11380
\end{array}
\]
In particular F>0 on the left side, F<0 on the right, G<0 on the bottom, and G>0 on the top. The entire certificate uses finite rational comparisons and the listed operations; no approximate root is assumed.

All functions involved are continuous on R. For completeness, apply the Poincaré–Miranda theorem via Brouwer's fixed-point theorem: set J=(-F,G) and consider the continuous self-map of R defined by x↦proj_R(x-J(x)), where the projection clamps each coordinate separately to its interval. A fixed point exists. On a lower-coordinate face the corresponding component of J is strictly negative, so clamping x-J(x) cannot give that lower coordinate. Similarly on an upper-coordinate face the component is strictly positive and the image is not at that upper coordinate. Thus a fixed point is interior; since each image coordinate is then interior, clamping did not change it, and J=0. At this parameter point both side centroid equations hold, with the correct seven-facet incidence and the top centroid already verified. This constructs the required realization. ∎

## Exact finite certificate replay

The two tables above were obtained by exact rational interval endpoint evaluation, with separate whole-rectangle evaluation and 4×16 segment evaluations on the boundary. All interval endpoints are rational. The arithmetic recipe and all input fractions are stated explicitly; a referee can replay it using fractions only. No numerical approximation to the zero, sign interpolation, or floating-point estimate is used in the proof. Numerical minimization and the stability of any iteration are irrelevant.


## Relation to earlier work

Schoen's source explicitly states on pp. 164–165, Section III(2), that his numerical classification does not establish exact stabilization. This note converts his separately written seven-facet conjecture into an exact existence theorem.

- [Schoen (1986), *A defect-correction algorithm for minimizing the volume of a simple polyhedron which circumscribes a sphere*](https://doi.org/10.1145/10515.10533), [p. 160](https://schoengeometry.com/a-poly-media/roundestpolyhedra.pdf#page=2).
- [Tarnai, Gáspár and Lengyel (2013), *From spherical circle coverings to the roundest polyhedra*](https://doi.org/10.1080/14786435.2013.800652), Philosophical Magazine 93(31–33), 3970–3982. Table 1, p. 3973, describes the seven-facet pentagonal prism; the technical numerical examples concern other face counts.
- [Lengyel, Gáspár and Tarnai (2017), *The Roundest Polyhedra with Symmetry Constraints*](https://doi.org/10.3390/sym9030041), Symmetry 9(3), 41. Their numerical investigations impose tetrahedral, octahedral or icosahedral symmetry.
- [Wayne Deeter, *Roundest Polyhedra, Monte Carlo Search*](https://deetour.net/oppp/minvols/montecarlo.html), Table 1-1, numerical runs made in 2015–16. His million runs for seven facets produced the pentagonal-prism symmetry type alone; this is not a nonexistence proof for other exact centroid-tangent realizations.

No earlier exact proof was identified in the sources checked; this is a scoped priority statement. The result is exact centroid tangency in the stated combinatorial type, not local or global volume optimality or convergence of any iteration.

## AI use

OpenAI Dot developed the construction, centroid equations and rational boundary certificate. A separate mathematical research agent independently checked the geometry, original question, all rational arithmetic comparisons and related work. No human review or formal proof-assistant verification is claimed.
