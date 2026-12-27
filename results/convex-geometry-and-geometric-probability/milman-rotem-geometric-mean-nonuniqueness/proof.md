::: slopquestion
Must a map of pairs of origin-symmetric convex bodies satisfying the eight properties of Theorem 9 (equivalently, the nine intended properties of the later Theorem 1.1) coincide with the geometric mean $G$?
:::

# Two means obeying the axioms

Work on origin-symmetric convex bodies with interior. Write $h_K,\rho_K$ for support and radial functions, and $K^\circ$ for polarity. Set $$L=\operatorname{conv}\{\sqrt{\rho_K(v)\rho_T(v)}\,v:v\in S^{n-1}\},\qquad
 U=L(K^\circ,T^\circ)^\circ.$$ Thus $U=\{x:x\cdot u\le\sqrt{h_K(u)h_T(u)}\ \forall u\}$ is the logarithmic mean of Böröczky--Lutwak--Yang--Zhang [@blyz]; $L$ is its polar-dual mean. For fixed $p\ge1$ let $$h_{A_p(X,Y)}=\left((h_X^p+h_Y^p)/2\right)^{1/p},\qquad
 H_p(X,Y)=A_p(X^\circ,Y^\circ)^\circ.$$ The support formula is sublinear by the $\ell_p$ triangle inequality. These are the classical Firey and polar means; Milman--Rotem already considered their joint iteration [@means]. We use it with the lower and upper geometric seeds: $$X_0=L,\quad Y_0=U,\qquad
 X_{i+1}=H_p(X_i,Y_i),\quad Y_{i+1}=A_p(X_i,Y_i).$$ The ordered sandwich is $H_1(K,T)\subseteq L\subseteq U\subseteq A_1(K,T)$. Indeed the first inclusion follows from the numerical harmonic--geometric inequality on each radial ray, the middle from $|u\cdot v|\sqrt{\rho_K(v)\rho_T(v)}\le\sqrt{h_K(u)h_T(u)}$, and the last from the numerical arithmetic--geometric inequality on supports. Monotonicity and $H_p\subseteq H_1\subseteq A_1\subseteq A_p$ give $X_i\subseteq X_{i+1}\subseteq Y_{i+1}\subseteq Y_i$. All bodies contain a fixed positive ball, and nested Hausdorff limits exist. Passing to the $A_p$ support formula shows the two limits coincide: denote their common value by $F_p(K,T)$.

Every $F_p$ obeys the intended nine axioms. The seeds and operations are idempotent and symmetric as applicable, and monotone in each argument. The initial sandwich persists throughout. The $L,U$ seeds both scale by $\sqrt{ab}$ under $(K,T)\mapsto(aK,bT)$, and each iteration is jointly homogeneous, so $F_p(aK,bT)=\sqrt{ab}F_p(K,T)$. This scaling and monotonicity imply Hausdorff continuity, by sandwiching nearby inputs between their $(1\pm\epsilon)$ dilates. Polarity exchanges $L$ and $U$ on the dual pair and exchanges the two update operations, hence $F_p(K^\circ,T^\circ)=F_p(K,T)^\circ$. In particular $F_p(K,K^\circ)$ is self-polar by symmetry, so is the unit ball (a self-polar body lies inside the unit ball by testing $x\cdot x$, and polarity gives the reverse inclusion). Finally a linear isomorphism maps geometric radial endpoints to geometric radial endpoints. Thus $L$ is equivariant, as is $U$ by $(MK)^\circ=M^{-T}K^\circ$. Both update maps commute with $M$ by their support and polar formulas, giving equivariance of $F_p$. Linear equivariance is on the stated full-dimensional domain.

# They are different

::: theorem
**Theorem 1**. *The maps $F_1$ and $F_2$ are different already in the plane.*
:::

::: proof
*Proof.* Put $k=20/9$, $t=9/25$, and take the unconditional diamond $K$ with vertices $(\pm k,0),(0,\pm1)$ and the hexagon $T$ with vertices $(\pm1/k,\pm t),(0,\pm1)$. In the positive quadrant their gauges $p_K,p_T$ and supports are $$\begin{split}
 p_K&=x/k+y,\quad p_T=\max(kx,k(1-t)x+y),\\
 h_K(s,v)&=\max(ks,v),\quad h_T(s,v)=\max(s/k+tv,v).
 \end{split}$$ The radial product hull $L$ is the signed convex hull of $(1,0),(3/5,12/25),(0,1)$. Indeed in each cone between the axes and $y=ktx=4x/5$, the geometric mean of the linear gauges is concave and homogeneous. If $a,b$ are its radial unit endpoints, $\sqrt{p_Kp_T}(\alpha a+\beta b)\ge\alpha+\beta$ for $\alpha,\beta\ge0$, so its hull there is exactly the triangle $0,a,b$. The dividing ray has product of gauges $25/9$ at $(1,4/5)$. Similarly the support halfspace conditions of $U$ reduce to those on the axes and the two dividing rays $v/s=45/64,20/9$, by concavity of the geometric mean of linear supports. They give $x\le1,\ y\le1,\ x+45y/64\le5/4,\ x+20y/9\le20/9$. Consequently $U$ is the signed convex hull of $(1,16/45),(4/5,16/25),(0,1)$.

The exact integer certificate below gives at $u=(64,45)$ $$h_{F_1(K,T)}(u)\ \ge\ {70811400\over1000000}
 \ >\ {908026000000\over12827032012}
 \ \ge\ h_{F_2(K,T)}(u).$$ Here the cross-product difference is $274094614536800$.

For clarity we justify the finite one-sided certificate. Polygon vertices are integers scaled by $Q$. For consecutive counterclockwise vertices $a,b$, the gauge is the maximum over edges of $Q\det(u,b-a)/\det(a,b)$. Positive-quadrant support vertices are chosen by a dot-product maximum. Unconditionality lets us round coordinates down without leaving a body. For $p=1$ the midpoint of two support vertices is an admissible support point of $A_p$. For $p=2$, if the integer vertices are $s,t$ with $a=s\cdot u,b=t\cdot u$, its scaled support point is $${as+bt\over\sqrt{2(a^2+b^2)}}.$$ This follows from the Firey support formula and Cauchy--Schwarz (also for support ties). Rounding the denominator up and coordinates down produces an inner point. For $H_p$, the radial point along $u$ is $u/m_p(p_X(u),p_Y(u))$, where $m_p$ is the scalar $p$-mean. Round the two gauges up in units $1/R$, their scaled mean up to an integer, and the final coordinates down. Signed convex hulls of these points give inner bodies. Every genuine iterate contains the unit diamond, which may therefore be added to all inner hulls. Monotonicity propagates the one-sided inclusions, even if approximate iterates are not nested.

For $F_1$ start with exact $L$ and an inward-rounded $U$. For $F_2$ use the dual iteration: its seeds are $U^\circ,L^\circ$. An outer-rounded $U$ and exact $L$ give inscribed polar approximations by sampling $u/h_P(u)$ and rounding inward. After five steps the lower polygon for this dual iteration lies inside $F_2(K,T)^\circ$. Its polar therefore contains $F_2(K,T)$; the support of that polar is the polygon gauge used for the upper bound. The verifier uses only integers, including square roots rounded with integer arithmetic. No convergence rate or unverified numerical approximation is involved. ◻
:::

# Exact certificate {#exact-certificate .unnumbered}
Use scales $Q=10^6,\ R=1000$ and directions
$
 {\cal D}=\{(64,j):0\le j\le64\}\cup\{(j,64):0\le j<64\}.
$
All polygon vertex lists below are in integer coordinates, representing bodies after division by $Q$. For any finite list $V$, let $S(V)$ be the vertex list of the convex hull of all coordinate sign changes of the points of $V$, together with $(\pm Q,0),(0,\pm Q)$. Keep the vertices in counterclockwise order and discard collinear intermediate vertices. For a polygon $P$ let $s_P(u)$ maximize $(u\cdot s,s_1,s_2)$ lexicographically over its vertices, and let
$
 g_P(u)=\max_{(v,w)}\frac{Q\det(u,w-v)}{\det(v,w)}
$
where the maximum is over consecutive counterclockwise vertex pairs. All denominators are positive. Floors of vectors and divisions by scalars below are componentwise. Define $J_1(a,b)=\lceil(a+b)/2\rceil$ and $J_2(a,b)=\lceil\sqrt{\lceil(a^2+b^2)/2\rceil}\rceil$.

For each pair $X,Y$, and each $u\in{\cal D}$, put $s=s_X(u)$, $t=s_Y(u)$, $a=u\cdot s$, $b=u\cdot t$, and $c=\lceil Rg_X(u)\rceil,\ d=\lceil Rg_Y(u)\rceil$. The successor pair of integer polygons is
$
 X'=S\left(\left\{\left\lfloor\frac{QRu}{J_p(c,d)}\right\rfloor:
 u\in{\cal D}\right\}\right),\quad
 Y'=S\left(\{v_p(u):u\in{\cal D}\}\right),
$
$
 v_1(u)=\left\lfloor\frac{s+t}{2}\right\rfloor,\qquad
 v_2(u)=\left\lfloor\frac{as+bt}{\lceil\sqrt{2(a^2+b^2)}\rceil}\right\rfloor.
$
Only the corresponding $p$ is used. Ceilings of roots are the least nonnegative integers whose squares are at least the given integer. Define
$
 T(P)=S\left(\left\{\left\lfloor\frac{Q^2u}{u\cdot s_P(u)}\right\rfloor:
 u\in{\cal D}\right\}\right).
$
Initialize
$
 \begin{aligned}
 A&=S(\{(Q,0),(3Q/5,12Q/25),(0,Q)\}),\\
 B_-&=S(\{(Q,\lfloor16Q/45\rfloor),(4Q/5,16Q/25),(0,Q)\}),\\
 B_+&=S(\{(Q,\lceil16Q/45\rceil),(4Q/5,16Q/25),(0,Q)\}).
 \end{aligned}
$
Apply five successor steps for $p=1$ from $(A,B_-)$, and let $P$ be the first resulting polygon. Apply five steps for $p=2$ from $(T(B_+),T(A))$, and let $E$ be the first resulting polygon. The finite integer enumeration gives, at $u=(64,45)$,
$
 \begin{aligned}
 s_P(u)&=(883245,317416),& u\cdot s_P(u)&=70811400,\\
 g_E(u)&=\frac{908026000000}{12827032012}.
 \end{aligned}
$
The cross-product difference is $274094614536800>0$. These exact values and the one-sided inclusions proved above certify the strict support inequality.

# Historical scope {#historical-scope .unnumbered}

The earlier eight-axiom posing is in *Irrational constructions in convex geometry* (received 3 October 2016, printed 2017), after Theorem 9 [@irrational]. Its list omits continuity, which follows as above. The later 2017 nine-axiom posing in *Powers and logarithms of convex bodies* [@powers] has a typographical error in the ball axiom; the authors' manuscript has $G(K,K^\circ)=B_2^n$, consistent with the earlier source. Brandenberg--Grundbacher's 2023 preprint (Section 7) and June 2026 revision explicitly retain the axiomatic uniqueness question [@bg]. Their direct $p$-mean iterations and the authors' geometric Banach-limit and ellipsoidal constructions are prior work. Our result is the strict distinction of two composites satisfying all the intended axioms, not the underlying seed or iteration definitions. No claim concerns the separate uniqueness question for powers of bodies.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the two self-dual mean constructions, selected the exact planar example, and produced the one-sided integer certificate. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently repeated the exact integer calculation and checked the axioms, nested-limit proof, polygon seed calculations and interval directions. Only internal mathematical review is asserted.

# Citation {#citation .unnumbered}

