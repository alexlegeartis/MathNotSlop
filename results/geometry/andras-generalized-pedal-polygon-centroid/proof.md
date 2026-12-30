# A criterion for the centroid of generalized pedal polygons (2011)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Abstract

We give a necessary and sufficient condition for the vertex centroid of a generalized pedal polygon to be the midpoint between the projection point and the original vertex centroid, for every projection point. The condition is a reciprocal-area-weighted balance of quadratic products of consecutive vertices. It yields the exact characterization of quadrilaterals as trapezoids and sufficient conditions for polygons with equal centered triangle areas or certain dihedral symmetries. This answers the conditions question in Remark 2.7 of András (2011).

## The question

András [1] considers a polygon $A_1,\ldots,A_n$, with vertex centroid $O$ and successive side midpoints $O_i$. Given a planar point $M$, let $M_i$ be the intersection of the line through $M$ parallel to $OO_i$ with the line containing side $A_iA_{i+1}$. Conjecture 3 was that the vertex centroid $G$ of $M_1,\ldots,M_n$ is the midpoint of $OM$. The author notes that the assertion is false for general polygons and asks:

> It is an open question to assure conditions for which conjecture 3 becomes a theorem.
>
> — András (2011), [Remark 2.7, p. 9](https://www.pedocs.de/volltexte/2013/7183/pdf/Andras_2011_The_centroid_of_some_generalized_pedal_configurations.pdf#page=10).

This is Remark 4 on p. 7 of the [author's version](https://www.math.ubbcluj.ro/~andrasz/feladatok/geometria.pdf#page=7). The source uses vertex centroids (averages of position vectors) and unrestricted real affine coefficients for projection onto the side lines. It proves the generalized property for triangles and the orthogonal-projection case for regular polygons, and records the observation that the generalized property holds for trapezoids. We give an exact criterion for arbitrary admissible polygons and prove the converse in the quadrilateral case.

## The criterion

Let $a_i=A_i-O$, with cyclic subscripts, so $\sum_i a_i=0$. Put

$$
p_i=\frac{a_i+a_{i+1}}2,\qquad
e_i=a_{i+1}-a_i,\qquad
D_i=\det(a_i,a_{i+1}).
$$

The condition $D_i\ne0$ for every $i$ is exactly what is needed for the proposed projection to be defined uniquely for every planar $M$: it means that the side direction $e_i$ and the projection direction $p_i$ are independent. If some $D_i=0$, a unique parallel-direction intersection for arbitrary $M$ is impossible. Every nondegenerate convex polygon in boundary order is admissible because its vertex centroid is strictly interior and lies off every supporting side line.

**Theorem.** For every such admissible polygon, define

$$
T=\sum_{i=1}^{n}
\frac{a_{i+1}a_{i+1}^{\mathsf T}-a_i a_i^{\mathsf T}}{D_i},
\qquad J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

Then the generalized pedal centroid satisfies

$$
G-O=\frac{M-O}{2}-\frac1{2n}TJ(M-O).
\tag{1}
$$

In particular, $G$ is the midpoint of $OM$ for every $M$ if and only if $T=0$.

This is an explicit test in the original vertex coordinates, consisting of three scalar equations because $T$ is symmetric. Each denominator is the signed double area of a triangle $OA_iA_{i+1}$. Equivalently, the matrix balance is

$$
\sum_{i=1}^n(D_{i-1}^{-1}-D_i^{-1})a_i a_i^{\mathsf T}=0.
$$

No pedal points need to be constructed to test the condition.

*Proof.* Write $x=M-O$ and $m_i=M_i-O$. The projection onto $p_i+\mathbb R e_i$ along $p_i$ satisfies

$$
m_i=p_i+e_i\frac{\det(x,p_i)}{\det(e_i,p_i)}
=p_i+L_i x,\qquad
L_i=\frac{e_i(Jp_i)^{\mathsf T}}{D_i},
$$

since $\det(e_i,p_i)=-D_i$ and $\det(x,p_i)=-x^{\mathsf T}Jp_i$. Using $ba^{\mathsf T}-ab^{\mathsf T}=\det(a,b)J$ gives

$$
\begin{aligned}
L_iJ&=\frac{e_i p_i^{\mathsf T}}{D_i}\\
&=\frac J2+
 \frac{a_{i+1}a_{i+1}^{\mathsf T}-a_i a_i^{\mathsf T}}{2D_i}.
\end{aligned}
$$

Therefore $(\sum_i L_i)J=nJ/2+T/2$. Multiply on the right by $-J$ and use $\sum_i p_i=0$ to obtain (1). As $J$ is invertible, the midpoint identity for every $M$ is equivalent to $T=0$. $\square$

After an invertible linear change of coordinates $B$, the matrix $T$ becomes $BTB^{\mathsf T}/\det B$. The criterion is thus affine invariant. It is also sufficient to require the midpoint identity on any open set of $M$, since the error in (1) is linear. In particular, if the projections are restricted to lie on the side segments, one can take $M$ in a neighborhood of $O$: at $O$ all projections are the side midpoints and the projections depend continuously on $M$. The same condition follows.

## Geometric consequences

If all the $D_i$ are equal, the numerator matrices telescope, so $T=0$. Thus equal signed areas of the successive side triangles about the vertex centroid suffice. This recovers triangles and affine images of regular polygons.

A further sufficient condition is a rotational symmetry through an angle other than $0$ or $\pi$, together with a reflection symmetry. Indeed, cyclic relabelling and reversal of polygonal order leave $T$ unchanged (a reversal changes both the sign of the numerator and that of the denominator). An orthogonal rotation $R$ preserving the polygon implies $T=RTR^{\mathsf T}$; a real symmetric plane matrix commuting with this rotation is scalar. Reflection $S$ gives $T=-STS^{\mathsf T}$ because $\det S=-1$. A scalar matrix with this property must be zero. All invertible affine images of such polygons also satisfy the criterion.

The condition allows examples without equal centered triangle areas. The counterclockwise pentagon

$$
(1,0),\quad(1/2,1),\quad(-1,1),\quad(-1,-1),\quad(1/2,-1)
$$

is strictly convex and has vertex centroid at the origin. Its successive $D_i$ are $1,3/2,2,3/2,1$. Reflection across the horizontal axis forces both diagonal entries of $T$ to vanish; its off-diagonal entry is

$$
\frac12-1+1-1+\frac12=0.
$$

Consequently the pedal-centroid identity holds even though these signed areas are not equal. In particular this pentagon is not an affine image of a regular pentagon.

## Quadrilaterals

**Corollary.** A nondegenerate convex quadrilateral has the generalized pedal-centroid property if and only if it is a trapezoid, meaning at least one pair of opposite sides is parallel.

*Proof.* Set $p=p_1$ and $q=p_2$. Then $p_3=-p$ and $p_4=-q$. The vectors $p,q$ form a basis, because

$$
\det(a_3-a_1,a_4-a_2)=8\det(p,q)
$$

is the nonzero doubled oriented area of the quadrilateral. In this basis write

$$
\begin{split}
a_1&=(u,v), & a_2&=(2-u,-v),\\
a_3&=(u-2,v+2), & a_4&=(-u,-v-2).
\end{split}
$$

The four side directions, after division by 2, are

$$
(1-u,-v),\quad(u-2,v+1),\quad(1-u,-v-2),\quad(u,v+1).
$$

Admissibility ensures $u,u-2,v,v+2$ are nonzero. The projections onto sides 1, 3 have horizontal projection direction; their linear parts are $(x,y)\mapsto(s_i y,y)$, where $s_i=e_{i,x}/e_{i,y}$. The projections onto sides 2, 4 have vertical projection direction; their linear parts are $(x,y)\mapsto(x,t_i x)$, where $t_i=e_{i,y}/e_{i,x}$. The constant terms average to zero because the four side midpoints sum to zero. Their average linear map is $\tfrac12 I$ precisely when

$$
\begin{aligned}
s_1+s_3&=\frac{2(u-1)(v+1)}{v(v+2)}=0,\\
t_2+t_4&=\frac{2(u-1)(v+1)}{u(u-2)}=0.
\end{aligned}
$$

Equivalently, $(u-1)(v+1)=0$. But the determinants of the actual opposing side directions are respectively $8(u-1)$ and $-8(v+1)$. Thus the condition is precisely that at least one opposing pair is parallel. $\square$

## Relation to earlier work

The original paper [1] cites András's earlier work on pedal polygons [2] and the geometry text of András and Szilágyi [3]. These are antecedents cited by the author; the 2011 paper explicitly introduces the generalized oblique projections and identifies the conditions question. Its regular-polygon theorem, triangle proof and trapezoid sufficiency observation are not new results here. The contribution is the exact reciprocal-area balance and deviation formula, the sufficiency consequences beyond those earlier cases, and the converse for quadrilaterals. The criterion covers all admissible polygons, without claiming a purely geometric classification of shapes beyond quadrilaterals or an answer to the separate more general affine question in Remark 2.13.

## References

1. Szilárd András. [The centroid of some generalized pedal configurations](https://doi.org/10.25656/01:7183). *Sutra: International Journal of Mathematical Science Education* 4(1), 59–72, 2011. See [Remark 2.7, p. 9 of the formally revised edition](https://www.pedocs.de/volltexte/2013/7183/pdf/Andras_2011_The_centroid_of_some_generalized_pedal_configurations.pdf#page=10) and [Remark 4, p. 7 of the author's version](https://www.math.ubbcluj.ro/~andrasz/feladatok/geometria.pdf#page=7).
2. Szilárd András. *About the centroid of podar polygons*. *Octogon Mathematical Magazine* 9(2), 864–868, 2001 (bibliographic details as cited in [1]).
3. Szilárd András and Zsolt Szilágyi. *Geometria II* (in Hungarian). Státus, Csíkszereda, 2006.

## AI Usage

OpenAI Dot developed the area-balance criterion, geometric consequences, and proofs.

## AI Reviewers

An independent AI review checked the exact original question, all parts of the mathematical proof, and relevant literature.
