#### The question.

Problem A32, printed page 42 of Croft, Falconer and Guy (Croft,
Falconer, and Guy 1991), recalls the restrictions on approximating
convex curves by positive sums of focal distances and asks whether the
situation is *radically different* for multifocal hyperbolas, defined by
a difference of two such sums. It is: the signed class approximates
every planar convex boundary. This answers the signed clause, not the
separate positive-sum classification, three-dimensional positive-sum
question, or taut-string questions.

<div class="theorem">

**Theorem 1**. *For any compact convex body $K\subset\mathbb R^2$ with
interior and every $\varepsilon>0$, there are $N$, distinct foci
$a_1,\ldots,a_N,b_1,\ldots,b_N$, and a real $c$, such that the entire
level $$\left\{x:\sum_{j=1}^N |x-a_j|-\sum_{j=1}^N |x-b_j|=c\right\}$$
is an analytic closed curve with strictly positive curvature, within
Hausdorff distance $\varepsilon$ of $\partial K$. The same statement
holds with absolute value around the difference and a positive
right-hand side.*

</div>

<div class="proof">

*Proof.* By smoothing the support function and adding a small ball we
may first approximate $K$ by a smooth convex body of positive curvature.
Translate it to contain $0$ in its interior, and denote its gauge by
$p_K$. Near $\partial K$, the Hessian of $p_K^2$ is positive definite:
the Hessian of $p_K$ vanishes in the radial direction by homogeneity and
is positive on tangent vectors to its levels by positive curvature; the
square adds the positive radial term $2\nabla p_K\nabla p_K^\top$.

Choose a function $F$ which equals $p_K^2$ near $\partial K$ and $|x|$
near zero and outside a large disk. Interpolate with radial cutoffs in
an inner region where both functions are less than one and an outer
region where both are greater than one. Then
$g=F-|x|\in C^\infty_c(\mathbb R^2)$, the only level $F=1$ is the target
curve, and near it $|F(x)-1|\geq c_0\operatorname{dist}(x,\partial K)$
for a constant $c_0>0$. Its outward normal derivative is bounded below
there by a positive constant.

*A signed distance potential.* Set $u=(-\Delta)^{1/2}g$ and
$d\mu=(2\pi)^{-1}\Delta u\,dx$. The fractional Laplacian formula off the
support of $g$ gives $D^k u(x)=O(|x|^{-3-k})$ at infinity. Thus the
smooth signed measure $\mu$ has finite variation and first moment and
has total mass zero, by the divergence theorem. The planar distribution
identity $\Delta |x|=|x|^{-1}$ has no atom at zero, since the flux
through a small circle tends to zero. Integration by parts gives
$$\int |x-y|\,d\mu(y)=\frac{1}{2\pi}\int\frac{u(y)}{|x-y|}\,dy=g(x).$$
For the last equality, the Poisson kernel
$P_t(y)=t/[2\pi(t^2+|y|^2)^{3/2}]$ integrates in $t$ to
$(2\pi|y|)^{-1}$. Fubini is justified by the decay of $u$ and the
locally integrable singularity. The multiplier $e^{-t|\xi|}$ of $P_t$
gives $P_t*u=-\partial_t(P_t*g)$. Hence integrating from zero to
infinity gives exactly $g$, with no constant or harmonic remainder.

*Removing foci near the target.* Let $\delta>0$ be a small tubular
width. In normal coordinates $(t,s)$, where $t$ is arclength and $s$
signed distance to the boundary, move each mass element with
$|s|<\delta$ to its footpoint’s offset $s=\delta$ or $s=-\delta$, with
the same sign of $s$. This preserves total mass zero. The mass moved has
variation $O(\delta)$, and each motion is at most $\delta$, so its
potential changes globally by $O(\delta^2)$. On the half-width tube the
change in $C^2$ tends to zero. To see this for the Hessian, use
$\|D^2 |x-y|\|\leq |x-y|^{-1}$. The original tube contributes
$O(\delta\log(1/\delta))$: in a local tubular chart at the footpoint of
$x$, integrate the kernel $1/\sqrt{t^2+(s-s_x)^2}$, using local
bi-Lipschitz bounds. The region $|t|\leq\delta$ contributes $O(\delta)$,
and the rest contributes $O(\delta\log(1/\delta))$. The pushed masses
have arclength density $O(\delta)$ on the two parallel curves at
distance at least $\delta/2$ from the smaller tube, so they obey the
same estimate. Farther charts contribute $O(\delta)$. The gradient
estimate uses only its bounded kernel.

Approximate the resulting measure by a finite rational atomic measure
$\nu$ of mass zero, supported outside the open $\delta$-tube. First
replace the tail by its signed mass at a fixed reference focus outside
the tube, using the first-moment tail to bound the uniform potential
error. Then quantize the compact support to nearby representatives and
rationalize the weights, adjusting the reference weight so they sum to
zero. For rounding, subtract the reference kernel from each kernel,
whose difference is globally bounded by the separation of the foci. For
derivatives on the smaller tube, all replacements can be made
arbitrarily accurate since the focal support is separated from this
tube. Choose these errors at most $\delta^2$. The resulting potential
$g_\nu=\int|x-y|\,d\nu(y)$ is within $O(\delta^2)$ of $g$ globally
uniformly and is $C^2$-close to $g$ on the smaller tube.

*Equal numbers of foci and the whole level.* For a unit vector $e$ put
$$B_R(x)=|x|+R-\tfrac12|x-Re|-\tfrac12|x+Re|.$$ On fixed compact sets
$B_R-|x|\to0$ in $C^2$. Globally Jensen’s inequality and the bound by
the quadratic mean give $$(2-\sqrt2)\min\{|x|,R\}\leq B_R(x)\leq R .$$
Choose a fixed large disk so that for $R$ at least its radius the lower
bound outside the disk exceeds $2+\|g\|_\infty$. Then choose $R$
sufficiently large that $B_R+g_\nu$ differs from $F$ by $O(\delta^2)$
uniformly on the disk and by an arbitrarily small $C^2$ error on the
smaller tube. The global lower bound excludes level one outside the
disk. Inside, the $O(\delta^2)$ error and the distance bound for $|F-1|$
exclude any level-one points outside the half-width tube. Normal fibers
cross the level exactly once there, by the positive normal derivative
and opposite signs at the two ends. The full level is thus an analytic
Jordan curve, lying away from all foci, with positive curvature from the
positive Hessian. It is strictly convex.

Subtract $R$ and clear rational denominators. The finite signed distance
sum has exactly equal numbers of positive and negative unit
coefficients, since the coefficients of $B_R-R$ sum to zero and so do
those of $g_\nu$. For the absolute-value version use the level $R-1$
before clearing denominators: the other sign would require
$B_R+g_\nu=2R-1$, excluded by $B_R\leq R$ for $R>1+\|g_\nu\|_\infty$.
Arbitrarily small independent motions separate repeated foci without
changing the exact coefficient balance. Since the foci stay away from
the target tube, these motions can be made uniformly small globally and
$C^2$-small locally, preserving all the strict estimates. Finally take
$\delta$ small enough for the required Hausdorff error. ◻

</div>

#### Related work.

Erdős and Vincze (Erdős and Vincze 1982) studied the restricted positive
class. Weighted multifocal hyperbolas and their local geometry also
occur in shape modeling (Gabdulkhakova and Kropatsch 2021). The more
specific assertion here concerns the entire level with unweighted foci
and strict convexity. Problem A32 cites Zamfirescu’s 1984
paper (Zamfirescu 1984); its full text was not available for our
priority check. We do not claim historical priority.

#### AI Usage.

OpenAI Dot located the signed A32 question and developed the signed
Riesz potential, focal transport and rational approximation, and
balanced far-focus construction. The proof is analytic.

#### AI Reviewers.

An independent OpenAI reviewer checked the exact signed source scope,
the Poisson identity and the tubular estimates, the global exclusion of
additional components, and the equal-count and absolute-value cases.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-cfg" class="csl-entry">

Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991.
*Unsolved Problems in Geometry*. Springer.
<https://doi.org/10.1007/978-1-4612-0963-8>.

</div>

<div id="ref-erdosvincze" class="csl-entry">

Erdős, Paul, and István Vincze. 1982. “On the Approximation of Convex,
Closed Plane Curves by Multifocal Ellipses.” *Journal of Applied
Probability* 19A: 89–96. <https://doi.org/10.2307/3213552>.

</div>

<div id="ref-gabdulkhakova" class="csl-entry">

Gabdulkhakova, Aysylu, and Walter G. Kropatsch. 2021. “Generalized
Conics with the Sharp Corners.” In *Iberoamerican Congress on Pattern
Recognition*.
<https://www.prip.tuwien.ac.at/people/krw/more/papers/2021/CIARP/Gabdulkhakova2021a.pdf>.

</div>

<div id="ref-zamfirescu" class="csl-entry">

Zamfirescu, Tudor. 1984. “Ellipsoïdes Et Hyperboloïdes généralisés.”
*Atti Della Accademia Delle Scienze Di Torino, Classe Di Scienze
Fisiche, Matematiche e Naturali* 118: 314–24.

</div>

</div>
