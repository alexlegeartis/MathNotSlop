# Original question

Ismailescu and Vojdany (Ismailescu and Vojdany 2009, 205, Conjecture 1) ask:

> An orthodiagonal quadrilateral has a $2$-by-$2$ grid dissection into four orthodiagonal quadrilaterals if and only if it is a kite. *Ismailescu and Vojdany, Conjecture 1, p. 205 (2009) (Ismailescu and Vojdany 2009).*

Orthodiagonal means that the diagonals are perpendicular. A $2$-by-$2$ grid uses two straight segments, one connecting each pair of opposite sides (Ismailescu and Vojdany 2009, 199). For the four cells to be nondegenerate quadrilaterals, the four endpoints are in the relative interiors of the sides and the two segments cross in the interior. By a kite we mean a convex quadrilateral with two pairs of equal adjacent side lengths, including rhombi. The authors proved that kites admit such a grid. [He (2026), Theorem 1, pp. 2–6](https://worldresearchstate.com/research/papers/WRS-P001642/v/1/paper.pdf#page=2) had already proved the full conjecture on 3 December 2026. His proof uses reciprocal corner scales, the same four-cycle determinant to establish concyclicity and a quadratic sign factorization to force a reflection axis. The argument below is an independently derived parameterization of the same mechanism, not a new resolution. The earlier preprint was identified after the original posting of this note.

# The four cut endpoints are concyclic

Let the outer corners be $A,B,C,D$ counterclockwise and the cut endpoints $P,Q,R,S$ on $AB,BC,CD,DA$ respectively. Put the crossing at the origin and write $$P=pU,\quad Q=qV,\quad R=-rU,\quad S=-sV ,
 \qquad p,q,r,s>0 ,$$ where $U,V$ are unit vectors. Put $c=U\cdot V$ and $h=\det(U,V)=\sqrt{1-c^2}>0$. If $c<0$, start the cyclic labeling at $B$ instead of $A$; the new pair $V,-U$ has positive dot product. Thus $0\le c<1$.

Let $J$ be the counterclockwise right-angle rotation. The orthodiagonality of the cell at $A$ makes $A$ perpendicular to $P-S$. Also, $A$ and the origin lie on opposite sides of the line $SP$: its segment inside the parent quadrilateral cuts off the corner triangle at $A$, and the origin is strictly inside $PQRS$. The same reasoning at all four corners gives positive numbers $w_A,w_B,w_C,w_D$ with $$A=\frac{-J(P-S)}{w_A},\quad
 B=\frac{-J(Q-P)}{w_B},\quad
 C=\frac{-J(R-Q)}{w_C},\quad
 D=\frac{-J(S-R)}{w_D}.$$ Collinearity of $A,P,B$ gives $\det(P-S,Q-P)=w_A P\cdot(P-Q)+w_B P\cdot(P-S)$, by expanding $\det(A-P,B-P)=0$. Applying this at all four marks and dividing by their respective radii gives $$\tag{1}
\begin{aligned}
 (p-qc)w_A+(p+sc)w_B&=(q+s)h,\\
 (q+rc)w_B+(q-pc)w_C&=(p+r)h,\\
 (r-sc)w_C+(r+qc)w_D&=(q+s)h,\\
 (s+pc)w_D+(s-rc)w_A&=(p+r)h .
\end{aligned}$$ If $c=0$, divide the rows by $p,q,r,s$. The sums of the odd and even left sides coincide, so $(q+s)(1/p+1/r)=(p+r)(1/q+1/s)$, yielding $pr=qs$.

If $c>0$, subtract the particular solution $(-h/c,h/c,-h/c,h/c)$ from the positive solution of (1). The difference is a nonzero homogeneous vector with positive first and third entries. The coefficient determinant is $$\begin{aligned}
 &(p-qc)(q+rc)(r-sc)(s+pc)\\
 &\quad -(p+sc)(q-pc)(r+qc)(s-rc)\\
 &=c(1-c^2)(p+r)(q+s)(pr-qs).
\end{aligned}$$ It must vanish, again giving $pr=qs$. This is precisely the intersecting-chords criterion for $P,Q,R,S$ to be concyclic. The first two homogeneous rows also show that $p-qc$ and $q-pc$ both have the same sign or both vanish: their products with the positive first and third entries have the same sign, since $p+sc,q+rc>0$. They cannot both be nonpositive, as this would give $pq\le pqc^2<pq$. Thus $p-qc,q-pc>0$, also true for $c=0$.

# The outer diagonals force a reflection

Normalize the lengths to $p=1,q=t,r=tu,s=u$, where $t,u>0$. Put $m=1-tc>0$ and $z=w_A/h$. The first, second, and fourth rows of (1) give $$\begin{aligned}
\frac{w_B}{h}&=\frac{B_0}{1+uc}, & B_0&=t+u-mz,\\
\frac{w_C}{h}&=\frac{C_0}{t-c}, & C_0&=1-t^2+tmz,\\
\frac{w_D}{h}&=\frac{D_0}{u+c}, & D_0&=1+tu-umz .
\end{aligned}$$ Here $t-c>0$ and $0<z<z_*=(t+u)/m$ because $w_A,w_B>0$.

The four direction vectors before rotating by $-J$ are $$a=(1,u),\quad b=(-1,t),\quad e=(-tu,-t),\quad d=(tu,-u)$$ in the basis $U,V$; $e$ is the direction for $C$. Write $\langle(x,y),(X,Y)\rangle_c=xX+yY+c(xY+yX)$ for the physical dot product in this basis. Since rotation preserves the dot product, clearing the positive denominators in $(A-C)\cdot(B-D)$ gives $$\begin{aligned}
 N(z)={}&\langle a,b\rangle_c C_0D_0(1+uc)
       -\langle a,d\rangle_c B_0C_0(u+c)\\
       &-\langle e,b\rangle_c zD_0(1+uc)(t-c)
       +\langle e,d\rangle_c zB_0(t-c)(u+c).
\end{aligned}$$ To check its sign, let $F=(t^2-1)(u^2-1)$. The quadratic coefficient and the two endpoint values are $$\begin{aligned}
 [z^2]N&=F\,tu(1-c^2)m,\\
 N(0)&=-F\,m(1+u^2+2uc),\\
 mN(z_*)&=-F\,(1+uc)^2(t^2-2tc+1).
\end{aligned}$$ For verification, the dot products in order are $tu-1+c(t-u)$, $u[t-u+c(tu-1)]$, $t[u-t+c(1-tu)]$, and $tu[1-tu+c(u-t)]$. Insert the linear coefficients $1,-m,tm,-um$ of $z,B_0,C_0,D_0$ to obtain the first identity. At zero the last two terms of $N$ vanish; at $z_*$ use $B_0=0$, $C_0=1+tu$, $D_0=1-u^2$.

Equivalently, writing $E=(1+uc)^2(t^2-2tc+1)$, these three identities give $$(t+u)N=-F\bigl[
  tu(1-c^2)(t+u)zB_0+m(1+u^2+2uc)B_0+Ez
 \bigr].$$ The bracket is positive, since $z,B_0,m>0$ and $t^2-2tc+1=(t-c)^2+1-c^2>0$. But the original quadrilateral is orthodiagonal, so $N(z)=0$. Hence $t=1$ or $u=1$.

If $t=1$, then $w_A=w_C$, and the reflection exchanging $U$ and $V$ exchanges $A$ and $C$ and fixes $B$ and $D$. Indeed it sends $a$ to $-e$ and negates $b,d$, and a reflection anticommutes with $J$. If $u=1$, then $w_B=w_D$ and the reflection $U\mapsto -V$, $V\mapsto -U$ exchanges $B,D$ and fixes $A,C$. In either case the quadrilateral is a kite.

#### The known direction.

One can also see the authors’ sufficiency directly. Put a kite at $(L,0),(0,H),(-R,0),(0,-H)$ for $L,R,H>0$. Draw the lines of slopes $1$ and $-1$ through $(x,0)$ for $\max(-R,-H)<x<\min(L,H)$. Their upper side marks are $(x+\varepsilon,\varepsilon)$ and $(x-\varphi,\varphi)$ with $\varepsilon=H(L-x)/(L+H)$ and $\varphi=H(x+R)/(R+H)$. These marks and their reflections are in the interiors of the four sides. The lateral cells are orthodiagonal by symmetry. For the upper cell the diagonal dot product is $(H-x)\varepsilon-(H+x)\varphi$; it is positive at the left endpoint of the closed interval, negative at the right endpoint, and continuous. An interior zero also makes the lower cell orthodiagonal by reflection. Thus there is a genuine grid.

The conjecture concerns grids. Without the requirement that the two cuts be full straight chords, the authors already gave four-piece orthodiagonal partitions of every orthodiagonal quadrilateral (Ismailescu and Vojdany 2009, 198).

# AI Usage

OpenAI Dot independently rediscovered the reciprocal-scale argument, the concyclicity criterion and the quadratic sign test. Symbolic integer-coefficient expansion was used to cross-check the identities; the proof requires no computational search.

# AI Reviewers

An independent OpenAI reviewer checked the original problem and the geometric, determinant, quadratic and reflection arguments.





Ismailescu, Dan, and Adam Vojdany. 2009. “Class Preserving Dissections of Convex Quadrilaterals.” *Forum Geometricorum* 9: 195–211. <https://www.researchgate.net/publication/252368426_Class_Preserving_Dissections_of_Convex_Quadrilaterals>.

He, Zixuan. 2026. “The Orthodiagonal 2 × 2 Grid Criterion.” WRS Research, WRS-P001642, version 1, 3 December. <https://worldresearchstate.com/research/papers/WRS-P001642/v/1/>.
