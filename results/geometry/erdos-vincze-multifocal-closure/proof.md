# The question

A multifocal ellipse is a level curve of a sum of distances to finitely many points. In 1958, Erdős and Vincze showed that an equilateral triangle cannot be approximated by such curves (Erdős and Vincze 1958, sec. 7), answering a question of Vázsonyi (Weiszfeld). Their 1982 paper leaves open whether the classes described there, including ordinary distance integrals and limits with a fixed number of foci, exhaust the possible limits (Erdős and Vincze 1982, sec. 3.1, p. 96). Croft, Falconer, and Guy repeat the classification question and also ask for the corresponding three-dimensional classification (Croft, Falconer, and Guy 1991, A32).



[Erdős and Vincze (1982), p. 96](https://users.renyi.hu/~p_erdos/1982-18.pdf#page=8)



We work with the filled sublevel sets $$\left\{x:\sum_{j=1}^N |x-y_j|\le c\right\},
  \qquad c>\min_x\sum_{j=1}^N |x-y_j|.$$ We call these *multifocal bodies*. Their boundaries are the corresponding level sets. No claim is made about signed multifocal hyperbolas or string constructions.

# The limit class

Let $X$ be the compactification of $\mathbb R^d$ obtained by identifying $y$ with $y/(1+|y|)$ in the open unit ball and adjoining its boundary; write $u_\infty$ for the point at infinity in a unit direction $u$. Put $v(y)=y/\sqrt{1+|y|^2}$ and set $$\begin{aligned}
 k(x,y)&=(1+|y|)\bigl(|x-y|-|y|+x\cdot v(y)\bigr),\\
 k(x,u_\infty)&=\tfrac12\bigl(|x|^2-(x\cdot u)^2\bigr).
\end{aligned}$$



**Theorem 1**. *Let $d\ge2$ and let $K\subset\mathbb R^d$ be a compact convex body with $0\in\operatorname{int}K$. Then $K$ is a Hausdorff limit of multifocal bodies if and only if there are $a\in\mathbb R^d$, $t>0$, and a probability measure $\mu$ on $X$ such that $$K=\{x:F(x)\le t\},\qquad F(x)=a\cdot x+\int_X k(x,z)\,d\mu(z).$$ Equivalently, $\partial K$ is a Hausdorff limit of multifocal boundaries.*



Thus the finite part is a positive measure $\nu=(1+|y|)\mu|_{\mathbb R^d}$ with $\int(1+|y|)^{-1}\,d\nu<\infty$, integrated against the centered distance kernel. The part at infinity is a quadratic form $x^\top Qx$, where $$Q=\tfrac12\int_{S^{d-1}}(I-uu^\top)\,d\sigma(u)$$ for a finite positive measure $\sigma$ on directions. Equivalently, $Q\succeq 0$ and $(d-1)\lambda_{\max}(Q)\le\operatorname{tr}Q$. Indeed, given such $Q$, let $B=\operatorname{tr}(Q)I/(d-1)-Q\succeq0$ and give each eigenvector of $B$ an atom of weight *twice* its eigenvalue. Then $\tfrac12\int uu^\top\,d\sigma=B$ and $\tfrac12\int d\sigma=\operatorname{tr}(Q)/(d-1)$. In the equivalent description the measures have any nonzero total weighted mass; rescale the entire potential and threshold to give a probability measure in the theorem.

#### Necessity.

The expansion $$|x-Ru|-R=-x\cdot u+\frac{|x|^2-(x\cdot u)^2}{2R}+O(R^{-2})$$ is uniform in $u$ for $x$ in a fixed ball. Also $v(Ru)=u+O(R^{-2})$. Thus $k$ is jointly continuous on each compact $x$-ball times $X$. Each $k(\cdot,z)$ is convex and vanishes at $0$. For every $r>0$ the sum $$\sum_{j=1}^d \bigl(k(re_j,z)+k(-re_j,z)\bigr)$$ is strictly positive: at a finite focus all terms are nonnegative by the triangle inequality and one is strict in a nonparallel direction; at infinity the sum equals $(d-1)r^2$.

Now suppose $K_i\to K$ with $K_i$ multifocal. Eventually $0\in\operatorname{int}K_i$ and $K_i\subset RB$ for a common $R$, with $B$ the unit ball. Divide the focal distance sum minus its value at $0$ by $Z_i=\sum_j(1+|y_{ij}|)^{-1}$. This gives $$F_i(x)=a_i\cdot x+\int_X k(x,z)\,d\mu_i(z),\qquad
 \mu_i=Z_i^{-1}\sum_j(1+|y_{ij}|)^{-1}\delta_{y_{ij}},$$ with a rescaled threshold $t_i\ge0$. The integral parts are bounded by some $M$ in absolute value on $(R+1)B$. Test the inequality $F_i(x)>t_i$ at an exterior point $x$ of norm $R+1$ opposite to $a_i$, in any direction if $a_i=0$. It gives $t_i+(R+1)|a_i|\le M$. After taking a subsequence, $a_i\to a$, $t_i\to t\ge0$, and $\mu_i$ converges weakly to a probability measure $\mu$ on $X$. Joint uniform continuity and a finite $x$-net on each ball give locally uniform convergence $F_i\to F$.

Interior points of $K$ eventually belong to $K_i$ by convergence of their support functions, and exterior points are eventually excluded. Hence $F\le t$ on $K$ and $F\ge t$ outside. If $t=0$, a small ball about $0$ would have $F\le0$, contradicting the strictly positive sum at the points $\pm re_j$ after cancellation of the linear term. If $F(x)=t$ at an exterior point, points $\lambda x$ with $\lambda<1$ near $1$ are still exterior but have $F(\lambda x)\le\lambda t<t$. Interior points have $F<t$ by the same scaling comparison with $\lambda>1$, using $F(0)=0<t$ at the origin. This proves the claimed sublevel and its boundary identity.

#### Sufficiency.

On any fixed ball approximate $\mu$ by finite probabilities at finite foci, replacing boundary atoms in $X$ by sufficiently far points. The resulting potential is, up to arbitrary uniform error there, a sum of positively weighted terms $|x-y|-|y|$ and a linear term $b\cdot x$. If $b\ne0$, one focus at $-T b/|b|$ with weight $|b|$ produces the latter to arbitrary precision as $T\to\infty$. Approximate the finitely many positive weights by positive rationals; the errors are controlled by $\bigl||x-y|-|y|\bigr|\le |x|$. Clearing denominators realizes the weights by multiplicities and rescales the threshold. If distinct foci are required, perturb repeated foci by a sufficiently small amount.

For $0<\delta<1$, convexity and $F(0)=0$ give $F\le(1-\delta)t$ on $(1-\delta)K$ and $F\ge(1+\delta)t$ on $(1+\delta)\partial K$. Approximate on a ball containing $(1+\delta)K$ with error less than $\delta t/2$. The new $t$-sublevel contains $(1-\delta)K$ and lies in $(1+\delta)K$: it is convex, contains $0$, and misses the outer boundary. Its threshold is strictly above its value at $0$. This gives Hausdorff convergence both of the bodies and, by the radial sandwich, of their boundaries. Conversely taking convex hulls preserves Hausdorff convergence, so boundary convergence to $\partial K$ implies convergence of the filled bodies.

#### Lower-dimensional limits.

The only additional compact limits are segments and points. To see the necessity, translate each approximant by a point of it tending to a given point in the relative interior of the limit, making that point the limiting origin. The exterior test above still bounds $a_i,t_i$ since it only needs $0\in K_i$. In an empty-interior limit $F\ge t$ everywhere, since a strict inequality $F<t$ would put a whole ball in the limit. But $F\le t$ on the limit, and $F(0)=0$, so $t=0$. A relative ball of dimension at least two supplies two nonparallel pairs $\pm u,\pm w$ in the limit. The sum of the two symmetric differences is strictly positive in every compactified focal direction, a contradiction. Segments arise from two foci as their level decreases to the minimum; points are limits of shrinking balls.

# A smoothly joined straight side

Let $I=[-2,-1]\cup[1,2]$ and define $$H(x,y)=\int_I\sqrt{x^2+(y-s)^2}\,ds-x,\qquad K_*=\{H\le3\}.$$ It is compact since $H(x,y)\ge |(x,y)|-3$, and has interior since $H(0,0)=3$ and $\partial_xH(0,0)=-1$. The theorem, after placing the origin at an interior point, makes it approximable. On $x=0$ the integral equals $3$ precisely for $-1\le y\le1$, and nowhere is it smaller. For $x<0$ one has $H>3$. Thus the vertical segment is a straight side. The integral is $C^1$ by dominated convergence of the distance derivatives (for any observation point at most one $s$ is exceptional); its gradient is zero at $(0,\pm1)$ by the equal interval lengths. The implicit function theorem supplies a $C^1$ boundary graph $x=g(y)$ at either endpoint, with $g'(\pm1)=0$.

No ordinary positive distance integral can realize $K_*$. Constancy on the side forces equality in the midpoint inequality for almost every focus, placing all foci on its line. Such a potential is invariant under reflection in the line, which therefore cannot support its full-dimensional sublevel. This argument also covers finite sums and general positive focal measures for which the ordinary distance integral is finite.

Nor can a sequence with uniformly bounded numbers of foci approximate $K_*$. Its limiting compactified measure would have finite support. Its potential is a finite positive distance sum plus a linear form and a positive semidefinite quadratic form. The side forces each finite focus onto its line and forces the quadratic form to vanish in that line’s direction: all contributing midpoint deficits are nonnegative. The restriction to that line is therefore piecewise affine and constant on the side. It is strictly larger immediately past the endpoint $y=1$, so there must be a positive focal atom of weight $m$ at $(0,1)$, giving slope $2m$ above $1$. Local Lipschitz continuity of that potential would then force $|x|\ge c(y-1)$ for some $c>0$ at nearby sublevel points with $y>1$. This contradicts the actual $C^1$ boundary graph with $g'(1)=0$.

# Related work

The reciprocal-distance scale already appears in the midpoint estimates of (Erdős and Vincze 1958, 30); that paper also gives a straight-sided limit with two endpoint foci and an escaping focus (Erdős and Vincze 1958, 34). The new characterization compactifies the normalized focal measures, including both finite and escaping mass. The smooth-ended example replaces the two endpoint atoms by intervals. Vincze, Kovács, and Csorvássy later excluded regular polygons and described further arclength-integral examples (Vincze, Kovács, and Csorvássy 2018).

# AI Usage

OpenAI Dot developed the compactified focal-kernel characterization, the converse approximation, and the smooth-ended straight-side example. No numerical certificate was used.

# AI Reviewers

An independent OpenAI reviewer checked the normalization, compactness and strict threshold, the converse approximation, lower-dimensional limits, the straight-side obstruction, and the scope of the primary source.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer-Verlag. <https://doi.org/10.1007/978-1-4612-0963-8>.





Erdős, Paul, and István Vincze. 1958. “Konvex, zárt síkgörbék Megközelítéséről.” *Matematikai Lapok* 9: 19–36. <https://users.renyi.hu/~p_erdos/1958-04.pdf>.





———. 1982. “On the Approximation of Convex, Closed Plane Curves by Multifocal Ellipses.” *Journal of Applied Probability* 19A: 89–96. <https://doi.org/10.2307/3213552>.





Vincze, Csaba, Zoltán Kovács, and Zsófia Fruzsina Csorvássy. 2018. “On the Generalization of Erdős–Vincze’s Theorem about the Approximation of Regular Triangles by Polyellipses in the Plane.” *Annales Mathematicae Et Informaticae* 49: 181–97. <https://arxiv.org/abs/1705.04318>.




