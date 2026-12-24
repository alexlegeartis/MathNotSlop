# Proof

# The questions and answers

Following [@soltan], consider disjoint $d$-polytopes $A,B$ with $m,n$ vertices. An antipodal pair consists of one vertex from each body on parallel supporting hyperplanes enclosing both bodies; an adjoint pair lies on two distinct parallel supporting hyperplanes separating the bodies. Denote the two counts by $p,q$, and the counts with the designated support contact a singleton by $\bar p,\bar q$, as in Definitions 1--2 of Soltan. Orient a normal so that the specified vertex of $A$ maximizes it and that of $B$ minimizes it. All counts are of labeled pairs, with ties allowed for the unbarred counts.

Soltan's Conjecture 1 asserts that any two full-dimensional convex bodies admit disjoint translations of the second attaining respectively $p\ge d^2$ and $q\ge d^2$. Conjecture 2 asserts equivalence of four universal bounds $p\le d^2$ or $q\le d^2$ for all disjoint translates or positive homothetic copies of the second body, and the condition that the two bodies are positively homothetic simplices. The separate Problem on p.631 asks:

> Determine sharp lower and sharp upper bounds for the values $p(T_m,T'_n)$, $\bar p(T_m,T'_n)$, $q(T_m,T'_n)$, and $\bar q(T_m,T'_n)$ as functions of $d,m$, and $n$ [@soltan p. 631].

The two conjectures were paraphrased above. Here are the answers.

::: theorem
Both conjectures are false for every $d\ge4$. For any $d\ge2$ and $m,n\ge d+1$ the sharp bounds, over all such disjoint polytopes, are $$\begin{array}{c|c|c|c}
\text{count}&\text{minimum}&\text{maximum } d=2&\text{maximum }d\ge3\\ \hline
p&1&m+n+\min(m,n)-2&mn\\
\bar p&1&m+n-1&mn\\
q&d&m+n+\min(m,n)-2&mn\\
\bar q&d&m+n-1&mn
\end{array}$$
:::

The lower inequalities are Soltan's Theorem 1; the matching constructions for arbitrary counts and the upper bounds are proved below.

# The two conjectures

For Conjecture 1, put $v_i=e_i-\mathbf1/(d+1)$ in the $d$-dimensional hyperplane orthogonal to $\mathbf1$, $i=1,\ldots,d+1$. Let $A=\operatorname{conv}\{v_i\}$, $B=\operatorname{conv}\{-s_iv_i\}$ with $0<s_1<\cdots<s_{d+1}$. These are simplices: the only linear dependence among $v_i$ is their sum, and $\sum \alpha_i s_i v_i=0$, $\sum\alpha_i=0$ forces $\alpha_i=0$. For a nonzero normal $u$, set $z_i=u\cdot v_i$, $M=\max_i z_i>0$. If $i$ maximizes the support of $A$ and $j$ minimizes the support of $B$, then $z_i=M$ and $s_j z_j=\max_l s_l z_l$, which requires $j\ge i$. Translations and positive scaling do not change this restriction. Thus both unbarred counts are at most $(d+1)(d+2)/2<d^2$ for $d\ge4$.

For Conjecture 2, put $A=\operatorname{conv}\{e_i:1\le i\le d+1\}$ in the affine hyperplane $\sum x_i=1$. Let $k=d-1\ge3$ and $B=A+t$ where $t=2(k,k,-2,\ldots,-2)$ has $k$ negative coordinates. For every $i\ne j$, choose a vector $u\in\{0,1\}^{d+1}$ with $u_i=0,u_j=1$, and choose remaining coordinates to maximize $t\cdot u$. The unscaled maximum loses at most $k+2$ from $2k$, so $t\cdot u\ge2(k-2)\ge2$. The supports of $A$ in this direction range from 0 to 1, and those of $B$ from $t\cdot u$ to $1+t\cdot u$. In particular the simplices are disjoint, $(e_i,e_j+t)$ is antipodal, and $(e_j,e_i+t)$ is adjoint. Every ordered pair of distinct indices works, so $p,q\ge d(d+1)>d^2$ even for translates of the same simplex. This refutes the proposed equivalence.

# Sharp minima for prescribed vertex counts

Take $L>0$, $L/d<c<L/(d-1)$ and $w=c\mathbf1$. For the antipodal construction, let $A$ be the hull of $0,Le_1,\ldots,Le_d$ and $m-d-1$ further points on a small sphere centered at $(L/d)\mathbf1$, selected from a cap whose outward normals are near $\mathbf1/\sqrt d$. The sphere is in $(0,L)^d$ and has coordinate sums $<dc$. Such cap points are exposed against the sphere and the original vertices by their own normals, since the dot product at the central normal is strictly larger than that of the original vertices. The old vertices remain exposed by negative-sum and coordinate functionals. Put $C=\operatorname{conv}(A\cup\{w\})$. Choose a small ball in $\operatorname{int}C$ with coordinate sums larger than the maximum sum on $A$ and smaller than $dc$. Let $B$ be the hull of $w$ and $n-1$ points on a cap of this ball facing away from $w$. Choose enough points to ensure full dimension; each is exposed by its own normal, and $w$ uniquely maximizes the sum. The two bodies are disjoint by their sums. All vertices of $B$ except $w$ lie in $\operatorname{int}C$, so only $w$ can be an outer support vertex. Orient such an outer support normal $u$ with $w$ maximizing; it obeys $$c\sum_i u_i\ge\max(0,L\max_i u_i).$$ This forces every $u_i>0$: if the largest coordinate is positive and some coordinate is nonpositive, the left side is at most $c(d-1)\max_i u_i<L\max_i u_i$; otherwise the sum is negative. The unique opposite vertex of $A$ is $0$. The pair $(0,w)$ is realized strictly by $u=\mathbf1$, giving $p=\bar p=1$.

For the adjoint construction instead take $A$ as the hull of $Le_i$ and $m-d$ vertices on a small spherical cap in the strict negative orthant, exposed by normals near $-\mathbf1/\sqrt d$. The hull contains zero (combine a negative vertex with the coordinate vertices) and every point has sum at most $L$. Take $B$ as the hull of $w$ and $n-1$ cap points in $w+(0,\infty)^d$ with normals near $\mathbf1/\sqrt d$. This is full dimensional with exactly $n$ vertices and disjoint from $A$. For any adjoint normal with $A$ maximizing and $B$ minimizing, $$\max(0,L\max_i u_i)\le h_A(u)<\min_B u\cdot x\le c\sum_i u_i,$$ which again forces $u_i>0$. The minimum on $B$ is uniquely $w$, and a maximizing vertex on $A$ must be one of the $Le_i$. Each is uniquely exposed with a strict gap by a normal near $\mathbf1$ whose $i$th entry is uniquely largest; the gap is strict at $\mathbf1$ because $dc>L$. Hence $q=\bar q=d$.

# Sharp upper bounds in dimension at least three

Take distinct real $x_i,y_j$ and points $$a_i=(x_i,0,-x_i^2,0,\ldots),\quad
 b_j=(0,-y_j,y_j^2,0,\ldots).$$ For $u_{ij}=(2x_i,2y_j,1,0,\ldots)$ the values on the first family are $x_i^2-(x_l-x_i)^2$, and on the second $(y_h-y_j)^2-y_j^2$. Thus $a_i$ strictly maximizes and $b_j$ strictly minimizes. Small generic perturbations of the points make both hulls full dimensional and preserve all finitely many strict inequalities. Translate $B$ far in the positive third-coordinate direction to realize every pair as strictly adjoint, or far in the negative direction to realize every pair as strictly antipodal. The bound $mn$ is trivial, hence sharp.

# The planar case

The outward vertex normal cones of a polygon give closed arcs on the unit circle, with boundaries the edge normals. For the two polygons use the maximum-support fan of $A$ and the minimum-support fan of $B$. Each arc has length $<\pi$.

Adjoint eligible normals form the nonempty open arc $\{u:h_A(u)<-h_B(-u)\}$, of length $\le\pi$, since it consists of unit normals strictly positive on all of $B-A$. For antipodal eligibility put $U_A=\{u:h_A(u)\ge h_B(u)\}$, and define $U_B$ conversely. These are complementary closed arcs with common endpoints: choose coordinates in which $A$ lies strictly left of $B$; on either halfcircle parametrize directions by $(s,\pm1)$. The support difference is strictly decreasing in $s$, with opposite infinite limits, because $\max_A x<\min_B x$. Each halfcircle has exactly one equality. The eligible set is $U_A\cap(-U_B)$, a single closed arc of length $\le\pi$: if $U_A$ is the shorter arc then it is contained in $-U_B$, otherwise the reverse containment holds.

In either eligible arc $I$, there are at most $m-1$ edge normals of the first fan and $n-1$ of the second, since all polygon edge normals cannot lie in a closed semicircle (their positive edge-length-weighted sum is zero, and the polygon is full dimensional). Let $a,b$ count the two sets of boundary events in $I$, $s$ their coincidences. Each boundary-free interval has one pair; crossing a single event introduces at most one new pair, and a coincident event introduces at most three including ties. An endpoint event obeys the same upper count. The barred count is at most $1+a+b-s\le m+n-1$; the unbarred count is at most $1+a+b+s\le m+n+\min(m,n)-2$.

For sharpness prescribe $m-1$ distinct outward normals in a tiny arc around $u_0$ and one opposite their sum; assign positive lengths 1 to the clustered edges and the norm of their sum to the last edge. Balanced normals and positive lengths give a convex polygon by cyclically joining the rotated edge vectors. Do the same for $n-1$ normals for the minimum-support fan of the second polygon (negate the polygon). For the barred maximum choose disjoint clusters; for the unbarred maximum choose the smaller cluster as a subset of the larger. Far translation of $B$ by $+Ru_0$ for adjointness or $-Ru_0$ for antipodality makes every clustered event and a small two-sided neighborhood eligible. The sweep visits all vertex labels of each polygon once in order, and all counted contributions are distinct (at a coincidence the two mixed pairs occur only at the tie). This realizes equality in the respective bounds.

# Related Work

Soltan already gives the minimum inequalities in Theorem 1. Work on antipodal pairs in a single finite set (e.g. Makai et al., arXiv:2103.13182) concerns different configurations. Targeted searches through December 2026 found no exact later treatment of these disjoint-body conjectures or maxima.

#### AI Usage.

OpenAI Dot derived the counterexamples, prescribed-vertex constructions and normal-fan estimates.

#### AI Reviewers.

Independent mathematical and primary-source review checked the two exact conjectures, the four sharp bounds, support conventions and degenerate cases.
