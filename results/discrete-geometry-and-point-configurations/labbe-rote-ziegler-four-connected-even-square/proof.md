# Proof

# Question and construction

In Section 8 of their 2018 preprint [@lrz p. 29], the authors exhibit
even triangulations without equal-area realizations, all having
separating triangles, and ask implicitly whether there is a
four-connected even example. We mean actual four-vertex-connectivity of
the triangulation graph and an even number of faces.

::: theorem
There is a proper four-connected triangulation of a square with sixteen
triangular faces that has no equal-area straight-line realization of its
combinatorial type.
:::

Let the outer corners be $A,B,C,D$ counterclockwise, the inner
quadrilateral $a,b,c,d$, and the three remaining vertices $p,q,r$. The
bounded oriented faces are $$\begin{array}{llll}
ABa&BCb&CDc&DAd\\
aBb&bCc&cDd&dAa\\
abp&bcp&cdq&dar\\
pcq&qdr&rap&pqr .
\end{array}$$ Use the outer unit square and coordinates
$$a=(1/2,1/4),\ b=(3/4,1/2),\ c=(1/2,3/4),\ d=(1/4,1/2),$$
$$p=(5/8,1/2),\quad q=(13/32,17/32),\quad r=(15/32,13/32).$$ This is a
genuine straight-line disk triangulation. The oriented double areas in
the listed order are $1/4$ four times, $3/16$ four times, $1/32$ four
times, then $13/256,11/512,7/256,13/512$; all are positive and sum to
two. The two nested quadrilaterals and the inner disk have consistently
oriented shared edges, and the boundary is the simple outer square. By
the winding-number area multiplicity argument, each point inside the
square off the image edges belongs to one triangle interior, and points
outside to none. The explicit coordinates give distinct vertices and the
cyclic face order at each vertex (the rational checker also checks
positive areas and incidence), so this is the stated proper
triangulation.

# Four-connectivity

Adjoin an exterior vertex joined to all four outer corners, obtaining a
triangulated sphere. Every three-cycle is a face: there are no diagonals
in either four-cycle of the two quadrilaterals; the three-cycles
crossing the rings are exactly the annular triangles. Inside the inner
square the common boundary neighbors of the pairs $p,q$; $q,r$; $r,p$
are respectively $c,d,a$, and the common core neighbor of each boundary
edge is respectively $p,p,q,r$. The only all-core triangle is $pqr$.
Triangles through the exterior vertex are its four incident faces. Thus
the sphere has no separating three-cycle and its graph is four-connected
by the standard triangulated-sphere criterion.

Delete at most three vertices of the original graph. Since the sphere
graph remains connected, every component of the remaining original graph
contains a surviving outer corner (otherwise it would have no connection
to the exterior vertex). The surviving corners are joined by outer edges
except when exactly two opposite corners survive. In that case at most
one non-boundary vertex was deleted; for $A,C$ use the two internally
disjoint paths $AabC$ and $AdcC$, and for $B,D$ use $BbcD$ and $BadD$.
One such path remains. Hence the remaining graph is connected in all
cases.

# Area obstruction

Suppose every face has area $1/16$ in a realization of the outer unit
square. Write $t=1/8$ for the common double area; the outer side
triangles force $$a=(\alpha_0,t),\quad b=(1-t,\alpha_1),\quad
 c=(1-\alpha_2,1-t),\quad d=(t,1-\alpha_3).$$ The four outer corner
triangles give $$(1-\alpha_i)\alpha_{i+1}=t+t^2$$ cyclically (indices
modulo four), with every $0<\alpha_i<1$. The strictly increasing
function $f(x)=(t+t^2)/(1-x)$ cannot have a nonconstant finite periodic
orbit: a strict increase or decrease would persist around the entire
cycle. Thus all $\alpha_i$ equal and the inner quadrilateral is a
square, formed by quarter-turn rotations about the center. Its eight
triangles have total area $1/2$. Normalize it by a similarity to the
unit square with $a=(0,0),b=(1,0),c=(1,1),d=(0,1)$. Now every inner face
has area $1/8$, common double area $s=1/4$.

The side triangles $abp,bcp,cdq,dar$ force
$$p=(1-s,s),\qquad q=(z,1-s),\qquad r=(s,w).$$ The triangles $pcq$ and
$rap$ give $(1-s)(1-z)=s+s^2=(1-s)w$, whence $1-z=w=5/12$. But the
triangle $qdr$ requires $z(1-w)=s+s^2=5/16$, whereas actually
$$z(1-w)=\frac{49}{144}=\frac5{16}+\frac1{36}.$$ This contradiction
proves the theorem. No area equation for $pqr$ is needed.

#### Scope and prior.

The source concerns even square triangulations, not the distinct problem
of triangular outer faces and arbitrary prescribed areas. This is an
explicit counterexample to the suggested absence in Section 8, and not a
claim of minimality or a general classification; Monsky's odd-parity
theorem is not used. An independent exact verification checks the rational
drawing and every deletion of at most three vertices.

#### AI Usage.

OpenAI Dot found the triangulation and derived the nested-square area
obstruction.

#### AI Reviewers.

Independent mathematical, source and rational arithmetic review checked
graph connectivity, realization and the incompatible area identities.
