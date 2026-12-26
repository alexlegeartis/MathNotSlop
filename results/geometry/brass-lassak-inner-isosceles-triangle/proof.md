# The conjecture and prior solution

**Priority correction (26 December 2026).** The conjecture goes back to [deValcourt (1967)](https://doi.org/10.5169/seals-25363), as attributed with the exact constant by [Lassak (2002), pp. 3079–3080](https://doi.org/10.1090/S0002-9939-02-06404-3) ([accessible primary text](https://www.researchgate.net/publication/242078189_Approximation_of_convex_bodies_by_axially_symmetric_bodies_vol_130_pg_3075_2002)). Lassak already refuted it using the same ellipse and a slight outward enlargement away from the four isosceles maximizers. Our 23 December 2026 note missed his solution. The proof below gives an explicit inward analytic deformation preserving central symmetry and positive curvature, rather than a new resolution of the historical conjecture. DeValcourt's 1967 full text was not independently inspected for this correction.

In *Problems on approximation by triangles*, Brass and Lassak ask for an inscribed isosceles triangle $T$ in every planar convex body $C$ satisfying (Brass and Lassak 2001, sec. II, p. 3 of the 2000 report) $$|C\triangle T|\leq \left(1-\frac{3\sqrt3}{4\pi}\right)|C|
 .$$ As $T\subset C$, this means $|T|/|C|\geq 3\sqrt3/(4\pi)$, where $|\cdot|$ denotes planar area. For unrestricted inscribed triangles this fraction is the classical sharp Blaschke–Sas bound (Brass and Lassak 2001; Sas 1939). We consider the Euclidean isosceles constraint only. The preceding conjecture in Brass and Lassak, for right triangles and fraction $1/\pi$, is separate.



**Theorem 1**. *Let $L=\operatorname{diag}(2,1)$. For every sufficiently small $\varepsilon>0$, the centrally symmetric analytic body $$C_\varepsilon=L\{r(\cos\theta,\sin\theta):
       0\leq r\leq 1-\varepsilon\cos^2(6\theta)\}$$ has positive curvature and every isosceles triangle $T\subset C_\varepsilon$ satisfies $$\frac{|T|}{|C_\varepsilon|}<\frac{3\sqrt3}{4\pi}.$$*



# Extremal poses in the ellipse

Let $B$ be the unit disk and $E=LB$. The largest triangle in $B$ has area $3\sqrt3/4$, with equality only for an equilateral triangle on the circle. To see this, vary each vertex separately to the boundary, using the affine dependence of signed area on each vertex. For boundary vertices with consecutive angular gaps $\alpha_i$ summing to $2\pi$, the area is $\tfrac12\sum_i\sin\alpha_i$. If a gap exceeds $\pi$, the area is less than $1$. Otherwise concavity of sine on $[0,\pi]$ gives the maximum and its unique equality type.

The largest triangle area in $E$ is therefore $M=(\det L)3\sqrt3/4$ and $M/|E|=3\sqrt3/(4\pi)$. Write $e_\theta=(\cos\theta,\sin\theta)$ and let $J$ be a positive quarter-turn. If $Le_\theta$ is an apex of an isosceles maximum-area triangle, its two legs have vectors $$L\left(-\tfrac32 e_\theta+\tfrac{\sqrt3}{2}Je_\theta\right),
 \qquad
 L\left(-\tfrac32 e_\theta-\tfrac{\sqrt3}{2}Je_\theta\right).$$ Their squared lengths differ by $-3\sqrt3\,e_\theta^\mathsf{T}L^\mathsf{T}LJe_\theta$. Since $L^\mathsf{T}L$ has distinct diagonal entries, this vanishes precisely when $\theta$ is a multiple of $\pi/2$. Such principal-axis poses do give isosceles triangles. The preimage arguments of their other two vertices are $\theta\pm2\pi/3$. Thus every vertex of an isosceles maximizer has preimage argument a multiple of $\pi/6$.

# Perturbing all extremal poses

Consider the compact set of labelled triples in $E$ with at least two equal mutual distances (degenerate triples are allowed). The subset on which all three preimages under $L$ are nonzero and satisfy $\cos^2(6\theta)>3/4$ is open relative to this space and contains every maximizer. Therefore the maximum area $M_0$ on its complement is strictly less than $M$. Choose $\varepsilon>0$ small enough that $$M_0<(1-3\varepsilon/4)^2M.$$ Every isosceles triple in $C_\varepsilon$ either belongs to this complement or has all three vertices in $(1-3\varepsilon/4)E$, by the radial formula. Its area is at most $(1-3\varepsilon/4)^2M$ in either case. But exact polar integration gives $$\frac{|C_\varepsilon|}{|E|}
 =\frac{1}{2\pi}\int_0^{2\pi}(1-\varepsilon\cos^2(6\theta))^2\,d\theta
 =1-\varepsilon+\frac38\varepsilon^2
 >(1-3\varepsilon/4)^2
 \qquad(0<\varepsilon<1).$$ This proves the strict area-ratio inequality.

Finally, the polar radius $r=1-\varepsilon\cos^2(6\theta)$ is positive and analytic. For $\varepsilon<1/73$ it satisfies $|r''|\leq72\varepsilon$ and $r\geq1-\varepsilon$, so the polar curvature numerator $r^2+2(r')^2-rr''$ is positive. The embedded radial curve has strictly increasing tangent angle making one full turn; each normal therefore has a unique supporting point, and the radial region is convex. The invertible linear map $L$ preserves analyticity, positive curvature and central symmetry. The same proof works near any noncircular ellipse after aligning its principal axes. We do not determine the sharp replacement for the conjectured constant.

# AI Usage

OpenAI Dot developed the radial perturbation and proved the strict area and curvature estimates in the 23 December version. During a separate literature check on 26 December, OpenAI Dot identified Lassak's 2002 solution, and the historical claim was corrected. The proof uses no numerical search or formal verification.

# AI Reviewers

An independent OpenAI reviewer checked the classification of isosceles maximizers in the ellipse, the compactness gap, the exact area identity, and positive curvature of the witness.





Brass, Peter, and Marek Lassak. 2001. “Problems on Approximation by Triangles.” *Geombinatorics* 10 (3): 103–15. <https://geombina.uccs.edu/past-issues/volume-x>.





Sas, Ernst. 1939. “Über Eine Extremumeigenschaft Der Ellipsen.” *Compositio Mathematica* 6: 468–70. <https://www.numdam.org/item/CM_1939__6__468_0/>.





De Valcourt, B. Abel. 1967. “Axially Symmetric Polygons Inscribed in and Circumscribed about Convex Sets.” *Elemente der Mathematik* 22 (6): 121–133. <https://doi.org/10.5169/seals-25363>.

Lassak, Marek. 2002. “Approximation of Convex Bodies by Axially Symmetric Bodies.” *Proceedings of the American Mathematical Society* 130 (10): 3075–3084. <https://doi.org/10.1090/S0002-9939-02-06404-3>.

Kravatskiy, Alexey, and Ivan Oseledets. 2026. *SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale*. <https://mathnotslop.github.io/overview/>.
