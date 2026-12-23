# The question and the sharp inequality

Balestro and Martini asked whether their Radon-plane theorem extends to arbitrary norms: *“It remains an open problem whether the Rosenthal–Szasz inequality, as stated in Theorem 1.1, holds for all normed planes.”* (Balestro and Martini 2019, 135) Their Theorem 1.1 contains both a bound for the length of a simple closed convex curve and a characterization of equality. The inequality always holds; the equality characterization can fail, even for a nonsmooth Radon norm.

Write $B$ for the unit disk, $P_B(K)$ for the norm length of the boundary of a planar convex body $K$, and $D=\operatorname{diam}_B K$. We use an auxiliary Euclidean structure to define the support function $h_K(u)=\max_{x\in K}\langle u,x\rangle$, polar $B^\circ$, and counterclockwise quarter-turn $J$. Put $W=JB^\circ$. The surface-area measure $S_W$ on the unit circle records Euclidean boundary length according to outward normal; for a polygon, each edge contributes its length at its outward unit normal. Write $\Sigma_B=\operatorname{supp}S_W$.



**Theorem 1**. *For every planar convex body $K$, $$P_B(K)\le \tfrac12D P_B(B).$$ Equality holds precisely when $h_{K-K}(u)=D h_B(u)$ for all $u\in\Sigma_B$. Constant width $D$ requires this identity for *all* unit directions.*





*Proof.* The dual norm of the functional $u$ is $h_B(u)$, so the distance in the norm between the two support lines with normal $u$ is $h_{K-K}(u)/h_B(u)$. Also $K-K\subseteq DB$. The classical norm-perimeter formula (Martini and Mustafaev 2007, 228, (3)–(4)) is $$P_B(K)=2V(K,W)=\int h_K(u)\,dS_W(u),$$ where $V$ is mixed area. In polygonal form, a Euclidean edge of length $s$ and normal $u$ has norm length $s h_W(u)$; the mixed-area identity exchanges the two arguments. Central symmetry makes $S_W$ even. Therefore $$D P_B(B)-2P_B(K)=\int\bigl(Dh_B-h_{K-K}\bigr)\,dS_W.$$ The integrand is continuous and nonnegative. It integrates to zero exactly when it vanishes on the support of the measure. Taking $K=B$ proves sharpness. ◻



For instance, if $B$ is strictly convex, then $B^\circ$ has a unique normal at each boundary point: the normal direction is determined by the supporting face of $B$, which is a singleton. The same holds for $W$. Its Gauss map is continuous and onto, so the preimage of any open normal arc is relatively open, nonempty, and has positive boundary length. Thus $\Sigma_B$ is the entire circle, and equality is equivalent to constant width. Some polygonal norms also have this implication; the hexagon below does not.

# Two hexagons

Let $\|(x,y)\|=\max\{|x|,|y|,|x+y|\}$. The counterclockwise vertices of $B$ are $$(1,0),\quad (0,1),\quad (-1,1),\quad(-1,0),\quad(0,-1),\quad(1,-1).$$ Let $K$ be the convex hull of the midpoints of successive edges. Every edge of $B$ has norm length $1$, as does every edge of $K$: the latter edge vectors, up to sign, are $(-1,\tfrac12),(-\tfrac12,-\tfrac12),(\tfrac12,-1)$. Both perimeters are $6$. The sets are centrally symmetric, and the vertices of $K$ have norm $1$, hence both diameters are $2$. But the norm widths of $K$ in the directions of the functionals $x+y$ and $x+y/2$ are $2$ and $3/2$, respectively: both functionals have dual norm one, and their maxima on $K$ are $1$ and $3/4$.





This norm is Radon. Indeed $B^\circ$ has vertices $\pm(1,0),\pm(0,1),\pm(1,1)$; rotating it through a quarter turn gives $B$. Equivalently its antinorm for the ordinary determinant equals its norm (Martini and Swanepoel 2006). The example concerns the nonsmooth extension in (Balestro and Martini 2019, 134): approximation preserves the inequality, but equality need not pass as a characterization. It does not contradict the strictly convex case.

# Which norms have rigidity?

Write $F_B(s)=\{x\in B:\langle s,x\rangle=h_B(s)\}$. Say a norm has *rigidity* if every equality body has constant width. Here is a test involving only its unit disk. For every unit $u$ and $0<t<h_B(u)$, the two opposite caps $$B\cap\{x:|\langle u,x\rangle|>t\}$$ must contain an entire supporting face $F_B(s)$ for some $s\in\Sigma_B$. This condition is necessary and sufficient. Indeed, if an equality body is not of constant width, its normalized difference body $C=(K-K)/D$ is a proper symmetric subset of $B$ meeting each $F_B(s)$, $s\in\Sigma_B$. A strict support gap gives $u,t$ with $C\subseteq\{|\langle u,x\rangle|\le t\}$; the caps contain no such whole face. Conversely, if the test fails, the truncation $C=B\cap\{|\langle u,x\rangle|\le t\}$ is a full-dimensional proper symmetric body meeting every measured face. It contains a boundary point of $B$, so $\operatorname{diam}_B C=2$. Applying the theorem to $K=C$ gives equality without constant width.



**Theorem 2**. *If $B$ is a polygon with vertex set $\mathcal V$, its norm has rigidity exactly when every vertex $w$ is the *unique* maximizer of $\det(v,x)$ over $x\in B$ for at least one $v\in\mathcal V$. In particular, a rigid polygonal norm has a multiple of four vertices. Regular $4m$-gons have rigidity; no centrally symmetric $(4m+2)$-gon has it.*





*Proof.* The edges of $B^\circ$ correspond to the vertices $v$ of $B$. After rotation, their normals are the directions $Jv$, and $\langle Jv,x\rangle=\det(v,x)$. If each vertex is exposed uniquely by such a normal, any normalized difference body that meets all the corresponding faces must contain all vertices.

Conversely, suppose $w$ is not uniquely exposed by a measured normal. By symmetry neither is $-w$. Expose $w$ by an ordinary linear functional $u$, scaled to have $h_B(u)=1$. Choose $0<t<1$ so close to one that the caps contain no other vertices. Each measured face then contains a point outside the two caps: a singleton cannot be either removed vertex, and every measured edge has an endpoint other than $w,-w$, since a boundary edge cannot join opposite vertices. The preceding truncation proves failure of rigidity.

Under the stated criterion there are as many measured directions as vertices. Each direction uniquely exposes one vertex, and $v\mapsto\sigma(v)$, its maximizer, is a permutation. Set $M(v)=\det(v,\sigma(v))>0$. Testing $-v$ in the maximization at $\sigma(v)$ gives $M(\sigma(v))\ge M(v)$. Going around each finite permutation cycle gives equality, whence $\sigma^2(v)=-v$ by uniqueness. Every cycle therefore has length four. Conversely, for a regular $4m$-gon centered at the origin the vector $Jv$ is itself a vertex and is uniquely supported by the normal $Jv$. ◻



# AI Usage

OpenAI Dot developed the midpoint-hexagon example, the cap and polygon rigidity criteria, and the determinant-permutation argument. It used the classical mixed-area identity for the universal inequality and wrote this note.

# AI Reviewers

A separate OpenAI Dot run checked the mixed-area argument against the original question, recomputed the hexagon perimeters, diameters and widths, and checked the cap characterization, polygon truncation and four-cycle argument. No human or Lean verification is claimed.





Balestro, Vitor, and Horst Martini. 2019. “The Rosenthal–Szász Inequality for Normed Planes.” *Bulletin of the Australian Mathematical Society* 99 (1): 130–36. <https://doi.org/10.1017/S0004972718000813>.





Martini, Horst, and Zokhrab Mustafaev. 2007. “On Reuleaux Triangles in Minkowski Planes.” *Beiträge Zur Algebra Und Geometrie* 48 (1): 225–35. <https://www.kurims.kyoto-u.ac.jp/EMIS/journals/BAG/vol.48/no.1/b48h1mar.pdf>.





Martini, Horst, and Konrad J. Swanepoel. 2006. “Antinorms and Radon Curves.” *Aequationes Mathematicae* 72: 110–38. <https://arxiv.org/abs/math/0409200>.




