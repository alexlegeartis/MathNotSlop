# Two noncentrally symmetric polygons with indistinguishable signed rotation sums (1987)

## The question

In his study of convex polytopes whose orthogonal projections onto complementary subspaces have equal volumes, McMullen (McMullen 1987, Conjecture 3, p. 271) proposed the following planar assertion: if $P_1,P_2$ are both noncentrally symmetric convex polygons, there is a rotation $\Psi$ such that $$|P_1+\Psi P_2|\ne |P_1-\Psi P_2|.$$ He notes that Rolf Schneider had already found counterexamples with general planar convex sets. The polygonal case is the question addressed here.

Write $|A|$ for planar area and $V(A,B)$ for mixed area. A *VP-polytope* is a polytope whose volumes of orthogonal projections onto every pair of orthogonal complementary subspaces are equal, where the volume in the zero-dimensional subspace is one. McMullen’s Theorem 2 says that a VP-polygon is precisely a polygon of area one whose difference body has fourfold rotational symmetry. Our examples also satisfy this additional normalization.

<div class="theorem">

**Theorem 1**. *There exist two noncentrally symmetric VP-dodecagons $A,B$ such that $|A+RB|=|A-RB|$ for every planar rotation $R$.*

</div>

## A discrete Fourier counterexample

Let $\theta_j=j\pi/6$ and $u_j=(\cos\theta_j,\sin\theta_j)$ for $j=0,\dots,11$. Specify polygons $A,B$ with these outward unit normals and corresponding edge lengths $$a_j=1+\tfrac12\cos(3\theta_j),
 \qquad b_j=1+\tfrac12\cos(5\theta_j).$$ The lengths are strictly positive. Both weighted normal sums vanish: the root-of-unity sums at frequencies $1$, $1\pm3$, and $1\pm5$ are zero. Hence the planar Minkowski existence theorem supplies the two nondegenerate polygons, unique up to translation. Neither is centrally symmetric, because in each case the lengths at $\theta_0$ and $\theta_6$ are unequal.

For a planar support function $h_K$ write $\mu_K=h_K+h_K''$ in the angular distributional sense; this is its surface area measure. Its $k$th Fourier coefficient is $(1-k^2)$ times that of $h_K$. Discrete Fourier orthogonality shows that the Fourier coefficients of $\mu_A$ and $\mu_B$ vanish except in the respective congruence classes $$\{0,3,9\}\pmod{12},\qquad \{0,5,7\}\pmod{12}.$$ In particular their odd Fourier supports are disjoint. The coefficients of either $h_K$ at $k\ne\pm1$ are obtained by dividing the corresponding bounded measure coefficients by $1-k^2$, so both support functions have absolutely and uniformly convergent Fourier series. Their first harmonics merely correspond to translations.

The mixed area formula is $$V(A,B)=\frac12\int h_B\,d\mu_A,\qquad
 |A+B|=|A|+|B|+2V(A,B).$$ Rotating $B$ multiplies the $k$th coefficient of its support function by $e^{-ik\alpha}$, where $\alpha$ is the angle of rotation. Replacing it by $-B$ additionally multiplies that coefficient by $(-1)^k$. Therefore only odd frequencies can contribute to $$V(A,R_\alpha B)-V(A,-R_\alpha B).$$ Every such contribution vanishes: at $k=\pm1$ the measure $\mu_A$ has zero coefficient, and at every other odd $k$ at least one of the corresponding Fourier coefficients of $h_B,\mu_A$ is zero. This proves equality for every rotation.

Moreover $\mu_A+\mu_{-A}$ and $\mu_B+\mu_{-B}$ both have uniform weights at the twelve normals. They are the area measures of the respective difference bodies, which by uniqueness are regular dodecagons centered at the origin. In particular these difference bodies have fourfold symmetry. Scaling $A$ and $B$ separately to area one preserves all mixed-area equalities and makes them VP-polygons by (McMullen 1987, Theorem 2).

## The intended product classification

Conjecture 3 was proposed as a step towards showing that at most one polygonal factor of a Cartesian-product VP-polytope can be noncentrally symmetric. Although the conjecture is false, this intended implication is true.

<div class="theorem">

**Theorem 2**. *An orthogonal Cartesian product of full-dimensional planar convex polygons and line segments is a VP-polytope if and only if every polygon is a VP-polygon, every segment has unit length, and at most one polygonal factor is noncentrally symmetric.*

</div>

Sufficiency is McMullen’s Theorem 4 (McMullen 1987). For necessity, a VP-polytope has volume one by comparing the zero-dimensional projection with the body itself. Comparing each factor subspace with its orthogonal complement then shows that each factor volume is one. Comparing a line in a polygon factor with its orthogonal complement shows that the polygon has equal widths in perpendicular directions (the other factor volumes are all one). Thus each polygon is VP.

Suppose two noncentrally symmetric polygon factors $A,B$ occur. It suffices to study two-dimensional projections in their orthogonal sum $\mathbb R^4$: the projections of the remaining factors onto its orthogonal complement contribute a product of unit volumes. In independent orthonormal bases $a_1,a_2$ and $b_1,b_2$ of the two polygon planes, consider $$E=\operatorname{span}(c_i a_i+s_i b_i:i=1,2),\quad
 E^\perp=\operatorname{span}(-s_i a_i+c_i b_i:i=1,2),$$ where $c_i,s_i>0$ and $c_i^2+s_i^2=1$. In these coordinates the projected bodies are $CA+SB$ and $-SA+CB$, with $C=\operatorname{diag}(c_i)$ and $S=\operatorname{diag}(s_i)$. Their pure area terms cancel because both polygons have area one. Equality of projected areas gives $$V(CA,SB)=V(-SA,CB).$$ Let $D=C^{-1}S$ and $J$ be rotation by $\pi/2$. By the linear covariance of mixed area and the identity $\det(D)D^{-1}=J^{-1}DJ$ for a diagonal $D$, the last equation is equivalent to $$V(A,DB)=V(-JA,DJB).
 \label{eq}$$ Every positive diagonal $D$ can be obtained this way. Furthermore the independent choices of bases show that <a href="#eq" data-reference-type="eqref" data-reference="eq">[eq]</a> holds for all separately rotated versions of the two polygons.

Write the support functions as $h_A=e_A+f$ and $h_B=e_B+g$, where $e_A,e_B$ are even and $f,g$ are odd under the antipodal map. By the VP property the even parts are $J$-invariant. Mixed area extends bilinearly and symmetrically to differences of support functions, and mixed even–odd terms vanish by antipodal invariance. Put $R_\alpha h(\theta)=h(\theta-\alpha)$ and $$(T_D h)(\theta)=|D u_\theta|h(\arg(Du_\theta)).$$ Linear maps preserve parity. Taking the odd–odd part of <a href="#eq" data-reference-type="eqref" data-reference="eq">[eq]</a> and using the change of sign from $-J$ on odd functions yields $$V(R_\alpha f,T_D R_\beta g)
 +V(R_{\alpha+\pi/2} f,T_D R_{\beta+\pi/2}g)=0
 \label{vanish}$$ for every $\alpha,\beta$ and positive diagonal $D$.

<div class="lemma">

**Lemma 1**. *For every noncentrally symmetric convex polygon, its support function has nonzero positive Fourier coefficients at some $k\ge3$ in each of the residues $1,3$ modulo four.*

</div>

<div class="proof">

*Proof.* Suppose its atomic area measure $\mu=\sum_j w_j\delta_{\theta_j}$ has every coefficient zero for sufficiently large positive $k$ in one odd class $r$ modulo four. At $k=r+4\ell$ these coefficients are proportional to $$\sum_j w_j e^{-ir\theta_j}(e^{-4i\theta_j})^\ell.$$ Group identical bases. Vanishing for all sufficiently large integers $\ell$ and an invertible Vandermonde matrix show that all grouped coefficients vanish. Hence they also vanish for every negative $\ell$. Reality of $\mu$ then gives vanishing on the other odd residue as well. So $\mu$ is antipodally symmetric by Fourier uniqueness, and its polygon is centrally symmetric up to translation by Minkowski uniqueness, a contradiction. For $k\ge3$ division by $1-k^2$ transfers nonzero coefficients to the support function. ◻

</div>

By the lemma select odd $m,n\ge3$ in the same congruence class modulo four with nonzero $f_m,g_n$. Reality gives $f_{-m}\ne0$ as well. Consider the coefficient at $e^{im\alpha-in\beta}$ in <a href="#vanish" data-reference-type="eqref" data-reference="vanish">[vanish]</a>. The coefficient of the first term is $$f_{-m}g_n V(e^{-im\theta},T_D e^{in\theta}).$$ The second term multiplies it by $e^{i(m-n)\pi/2}=1$. To justify the isolation, write mixed area in the form $\frac12\int T_D R_\beta g\,d\mu_{R_\alpha f}$, where $\mu_f=(\mu_A-\mu_{-A})/2$ is a finite signed measure. Integrating over $\alpha,\beta$ isolates the indicated smooth complex modes in both factors; Fubini is applicable because the support functions are bounded on compact angle sets and the measures have finite total variation.

There exists a positive diagonal $D$ for which the isolated mixed area is nonzero. Let $D_t=\operatorname{diag}(e^t,e^{-t})$ and $T_t=T_{D_t}$. Its one-parameter action on a smooth mode has infinitesimal generator $$Lh=(\cos2\theta)h-(\sin2\theta)h',$$ hence $$L e^{ik\theta}
 =\frac{1-k}{2}e^{i(k+2)\theta}
 +\frac{1+k}{2}e^{i(k-2)\theta}.$$ Starting from $n$ and reaching $m$ in exactly $r=|m-n|/2$ steps, the only path is the monotone chain with all indices at least three, and every coefficient along it is nonzero. Therefore the $m$th coefficient of $T_t e^{in\theta}$ has a nonzero $r$th derivative at $t=0$ (for $r=0$ it already equals one). This follows by repeated differentiation of the group action $T_t$ on the smooth single input. It is consequently nonzero for some $t$. If it is denoted by $c_{m,n}(t)$, the mixed area equals $$V(e^{-im\theta},T_t e^{in\theta})
   =\pi(1-m^2)c_{m,n}(t)\ne0.$$ The isolated coefficient in <a href="#vanish" data-reference-type="eqref" data-reference="vanish">[vanish]</a> is twice a nonzero number, a contradiction. This establishes the product necessity.

## Related Work

The negative answer to Conjecture 3 concerns the exact polygonal question in (McMullen 1987); the source itself credits Schneider’s counterexamples for general planar convex sets. The second theorem establishes a necessity within orthogonal Cartesian products and uses the known sufficiency from Theorem 4. We do not prove that every VP-polytope is such a product (Conjecture 1), nor that every polytope with projection body equal to its difference body is a Cartesian product (Conjecture 2).

## AI Usage

OpenAI Dot identified the question, developed the discrete Fourier counterexample and the anisotropic projection proof, checked source and related literature, and prepared this note.

## AI Reviewers

An independent coordinating OpenAI Dot mathematical and source review verified the balanced polygon data, disjoint Fourier supports, mixed-area covariance, parity and Fourier isolation, the finite Vandermonde argument and diagonal group generator. No external referee or formal proof is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-mcm" class="csl-entry">

McMullen, Peter. 1987. “Volumes of Complementary Projections of Convex Polytopes.” *Monatshefte für Mathematik* 104: 265–72. <https://doi.org/10.1007/BF01294650>.

</div>

</div>
