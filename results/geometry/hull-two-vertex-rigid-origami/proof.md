# Original question

> “Building off of Theorem 14.6, do all two-vertex, rigid-foldable crease patterns have connected configuration spaces? ” *Thomas C. Hull, *Origametry* (2020), [Open Problem 14.3, p. 318](https://doi.org/10.1017/9781108778633.019) (Hull 2020).*

Hull’s configuration space records signed crease angles of actual noncrossing rigid foldings of a region of the plane (Hull 2020, Definition 13.9 and Section 14.2).



**Theorem 1**. *There is a simple polygonal disk with exactly two interior crease vertices and seven creases that admits a rigid folding from the flat state using all seven creases, but whose configuration space is disconnected.*



# The crease pattern

Put $A=(0,0,0)$, $B=e_x=(1,0,0)$, $\delta=1/1000$, and use the rectangle $Q=[-\delta,1+\delta]\times[-\delta,\delta]$ in the $xy$-plane. Let $$p_1=(-113/30,8/15,0),\qquad p_2=(-377/270,32/135,0).$$ The sheet is $Q$ with four triangular extensions: $$T_i=\operatorname{conv}\{A,2p_i+\delta e_y,2p_i-\delta e_y\},
 \qquad B-T_i,\qquad i=1,2.$$ At $A$ the two triangles have disjoint slope intervals $0.14<y/(-x)<0.15$ and $0.16<y/(-x)<0.18$, respectively. Both attach to $Q$ at disjoint intervals strictly inside its left edge. Beyond that edge the added parts are quadrilaterals; at $B$ the construction is the planar half-turn of this one. Thus the union is a simple polygonal disk.

Crease 1 is $AB$. The three other creases at $A$ point along $d_2,d_3,d_4$, and at $B$ along their negatives, where $$d_1=e_x,\quad d_2=(-5,12,0)/13,\quad
 d_3=(-63,16,0)/65,\quad d_4=(-3,-4,0)/5.$$ Stop these rays upon reaching the boundary of $Q$. Their slopes $12/5,16/63,-4/3$ show that the endpoints are still on the sheet boundary and that both extensions at each vertex lie in its $3$–$4$ panel. The upper and lower panels are common to the two stars. The four other panels are the two *wings* of each star. In $Q$, the wings at $A$ lie at $x\leq0$, and those at $B$ at $x\geq1$.

See the crease-pattern schematic in the PDF.

# Local modes and a global placement

The sector angles are $(a,b,\pi-a,\pi-b)$, with $a=2\arctan(3/2)$, $b=2\arctan(1/2)$, $a+b<\pi$. Write $R_d(v)$ for rotation about $d$ through $2\arctan v$. Angles are signed with respect to the counterclockwise traversal of each star. The shared crease has the same signed value at both stars: both its axis and the traversal from one common panel to the other reverse at $B$.

For $0<\rho_1<\pi$, the only possible local tuples in half-angle tangents, $t=\tan(\rho_1/2)$, are $$\label{eq:modes}
  (t,2t,-t,2t) \quad\text{and}\quad (t,-t/7,t,t/7).$$ These are the standard two degree-four modes (Hull 2020, Theorem 13.22); here is a derivation including the endpoint exclusion needed here. For the folded unit rays $r_j$, compute $r_2\cdot r_4$ about $r_1$ and about $r_3$. Both expressions have the form $-\cos a\cos b-\sin a\sin b\cos\rho$, with $\rho$ the hinge angle at the intervening ray. Thus $\cos\rho_1=\cos\rho_3$. Computing $r_1\cdot r_3$ in the same way gives $\cos\rho_2=\cos\rho_4$. The quaternion lifts $q_j=(\cos(\rho_j/2),\sin(\rho_j/2)d_j)$ satisfy $q_1q_2=\eta q_4^{-1}q_3^{-1}$, $\eta=\pm1$, by the cyclic rotation identity. If $\rho_2=0$, this would require the nonparallel $d_1,d_3$ rotations to cancel. If $|\rho_2|=\pi$, then $|\rho_4|=\pi$, and the $xy$ component would require $d_2,d_4$ to be parallel. Neither is possible. Hence the tangents can be written $(t,u,\epsilon t,\kappa u)$ with $tu\ne0$ and $\epsilon,\kappa=\pm1$. Their common quaternion normalizations cancel. Scalar and vertical components give $$1-tu\cos a=\eta(1+\epsilon\kappa tu\cos a),\qquad
 tu\sin a=-\eta\epsilon\kappa tu\sin a.$$ So $\eta=1$, $\epsilon\kappa=-1$; the remaining components give $t(d_1+\epsilon d_3)+u(d_2+\kappa d_4)=0$, yielding <a href="#eq:modes" data-reference-type="eqref" data-reference="eq:modes">[eq:modes]</a>. The same equations verify the converse rotation identities, including the flat tuple at $t=0$.

Fix the upper common panel in place. If both stars use the first mode, the lower one is rotated by $D_t=R_{e_x}(-t)$, and the two $3$–$4$ wings have rotations about $A,B$, respectively, $$F_t=R_{d_2}(2t)R_{d_3}(-t),\qquad G_t=R_{d_4}(2t).$$ The rotations of the other wings about $A,B$ are $R_{d_2}(2t)$ and $G_tR_{d_3}(-t)$, respectively. These follow by crossing the intervening rays starting at the upper panel; at $B$ the crossing across $-d_4$ is clockwise. The cyclic identities give the same lower panel at either star. This constructs a continuous, piecewise rigid map. Conversely the signed angles and the fixed upper panel determine the placement through successive hinge rotations. The arithmetic below follows from the formula $$R_d(v)w=\frac{(1-v^2)w+2v(d\times w)+2v^2(d\cdot w)d}{1+v^2}.$$

# The two crossings and the intervening embedding

At $t=1$ and $t=2$, respectively, there are the coincidences $$F_1p_1=B-G_1p_1=(1/2,8/3,8/3),\quad
 F_2p_2=B-G_2p_2=(1/2,32/27,16/27).$$ The two wing normals $F_te_z,G_te_z$ have cross products $$(81,48,-48)/625\quad\text{and}\quad(9396,1728,-3456)/36125,$$ respectively. The points $p_i$ and $B-p_i$ lie strictly inside their extensions. These are transverse interior crossings, which persist under small changes of placement: the intersection line of the two planes varies continuously nearby and still passes through both interior neighborhoods. Neither placement is valid, even as a limit of noncrossing foldings.

At $t=3/2$ the four folded rays at $A$ are $$r_1=e_x,\quad r_2=(-5,12,0)/13,\quad
 r_3=(9,20,12)/25,\quad r_4=(-3/5,4/13,48/65).$$ Adjacent sectors meet exactly in their common ray, as their planes are distinct and each sector angle is less than $\pi$. Sector $3$–$4$ is strictly above sector $1$–$2$’s plane off the apex. Sector $2$–$3$ is strictly to one side of sector $4$–$1$’s plane: the determinants $\det(r_4,r_1,r_2)=576/845$ and $\det(r_4,r_1,r_3)=144/325$ are positive. Thus the entire local fan is embedded, and so is the congruent fan at $B$.

For the remaining comparisons put $u_i=F_{3/2}p_i$, $v_i=-G_{3/2}p_i$. Exact coordinates are $$\begin{array}{c|ccc}
 &x&y&z\\ \hline
u_1&31/30&118/39&134/65\\
v_1&-31/30&46/15&2\\
u_2&563/1350&1982/1755&2182/2925\\
v_2&-563/1350&758/675&34/45
\end{array}$$ and $$\bigl(e_x\cdot(u_i\times v_j)\bigr)_{i,j=1}^2
  =\begin{pmatrix}
  -88/325&-424/14625\\ -424/14625&3416/219375
  \end{pmatrix}.$$ The squared norms of $p_1,p_2$ are $521/36<16$ and $5849/2916<9/4$. Thus each opposite pair of central lines $A+\mathbb R u_i$, $B+\mathbb R v_j$ has distance $\left|e_x\cdot(u_i\times v_j)\right|/\|u_i\times v_j\|>1/250$: bound the denominators by $16,6,6,9/4$. Each arm stays within $\delta$ of its own central line. Also each line is at distance $>2/5$ from the opposite vertex, by the absolute $z$ coordinate of its direction divided by its norm. The remaining parts of the wings in $Q$ lie within $\sqrt2\delta$ of their own vertices. It follows that opposite wings do not meet.

The two common planes have normals $e_z$ and $(0,12/13,-5/13)$. All four vectors in the table have dot product $>2/5$ with each normal. An arm point off its vertex is that vertex plus $2s u_i+s e$, or plus $2s v_i+s e$, with $0<s\le1$ and $\|e\|\le\delta$. The arms therefore miss both common planes except at their vertices. The common panels meet along $AB$ only. Together these checks prove that the whole sheet is embedded at $t=3/2$.

There is also a rigid folding from flat using all the creases. The first-mode maps tend to the identity on the sheet as $t\to0$. For a direct proof of embedding near zero, extend a triangulation of the sheet respecting all creases to one of an enclosing rectangle. Project the folding to the $xy$-plane and extend the planar displacement piecewise affinely, taking zero displacement at extra vertices. On each triangle the displacement derivative tends to zero. For small $t$ the displacement has Lipschitz constant less than one on the entire rectangle, by subdividing each segment at triangle boundaries. The projected map, hence the folding, is injective. For $t\ne0$ all seven angles in this motion are nonzero.

# Separation in the full configuration space

Take the relatively open subset specified by $$\pi/2<\rho_{AB}<2\arctan 2,\qquad
 \rho_{A,2}>\pi/2,\qquad \rho_{B,2}>\pi/2.$$ Each star must use the first mode in <a href="#eq:modes" data-reference-type="eqref" data-reference="eq:modes">[eq:modes]</a>. A limit of such tuples within the configuration space is therefore a first-mode tuple at some $t\in[1,2]$. Both endpoints are forbidden, and each other limit still satisfies the three strict inequalities. The set is thus also relatively closed. It contains the fold at $t=3/2$ but not the flat state, proving disconnectedness. Even if the angle endpoints were identified, the same argument applies: the closure of this set has every absolute angle at most $2\arctan 4<\pi$, strictly inside the common angle chart.

# Related Work

Hull’s Theorem 14.6 records connectedness for a single interior vertex. The locked triangle twist in his Theorem 14.8, due to Abel, Hull, and Tachi, has more than two interior vertices. He and Guest (He and Guest 2019, fig. 7) give a different locked two-vertex realization: one intrinsic star has angles $90^\circ,90^\circ,45^\circ,45^\circ$, summing to $270^\circ$, so it is not an interior vertex of a planar sheet. Chen and Santangelo (Chen and Santangelo 2018) analyze branches near the unfolded state; Hu and Chen (Hu and Chen 2026) study the kinematics of developable degree-four couplings. In our example the kinematic branch remains continuous; two transverse crossings remove configurations from the noncrossing space. The sheet is a planar polygonal disk with a nonconvex boundary. We do not assert the same result for a prescribed rectangle or for a roomier class of motions that can add creases.

# AI Usage

OpenAI Dot designed the crease pattern and both collision barriers, proved the local-mode and global separation arguments, and used exact rational arithmetic to check the displayed rotation data.

# AI Reviewers

An independent OpenAI reviewer checked the original question, the distinction from He and Guest’s earlier example, both local modes, the two crossings, the intervening embedding, and the closed-and-open separation argument. The reviewer independently recomputed the rotation and intersection data.





Chen, Bryan Gin-ge, and Christian D. Santangelo. 2018. “Branches of Triangulated Origami Near the Unfolded State.” *Physical Review X* 8: 011034. <https://doi.org/10.1103/PhysRevX.8.011034>.





He, Zeyuan, and Simon D. Guest. 2019. “On Rigid Origami I: Piecewise-Planar Paper with Straight-Line Creases.” *Proceedings of the Royal Society A* 475 (2232): 20190215. <https://doi.org/10.1098/rspa.2019.0215>.





Hu, Yucai, and Ke Chen. 2026. “Explicit Kinematics of Developable Equimodular Degree-4 Vertex Couplings and Triangle-Based Kokotsakis Polyhedra.” *Thin-Walled Structures*, 114369. <https://doi.org/10.1016/j.tws.2025.114369>.





Hull, Thomas C. 2020. *Origametry: Mathematical Methods in Paper Folding*. Cambridge University Press. <https://doi.org/10.1017/9781108778633>.




