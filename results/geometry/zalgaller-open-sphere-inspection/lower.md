# A lower bound for open sphere inspection (1992)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** Every rectifiable open inspection curve of the unit sphere has length strictly greater than \(8.4\).

A curve is required to stay outside the open unit ball. Inspection means that its convex hull contains the closed unit ball: a point \(n\) of the sphere is visible from \(x\) precisely when \(x\cdot n\ge1\). Together with the companion upper bound this puts the minimum between \(8.4\) and \(9.57635\). The open question and the numerical trajectory are attributed to Zalgaller's 1992 manuscript by Finch [1]; Zalgaller's published construction is in [2].

## 1. A variation at the free endpoints

A minimizer exists by uniform compactness of bounded-length curves parametrized at constant speed and lower semicontinuity of length. Indeed each point is within the length bound of the whole curve, hence also of the origin in its convex hull. Support functions and distances to the origin pass to the limit. Let \(\gamma:[0,L]\to\mathbb R^3\) be a minimizer parametrized by arclength, with tangent \(T=\gamma'\) almost everywhere.

For smooth \(f\ge0\) and constant \(w\) with \(|w|\le1\), the variation
\(\gamma+\varepsilon f(\gamma+w)\), \(\varepsilon\ge0\), is feasible. A witness \(\gamma\cdot n\ge1\) still sees \(n\), and \(\gamma\cdot(\gamma+w)\ge |\gamma|(|\gamma|-1)\ge0\) preserves the exterior condition. Differentiating length from the right yields
\[
 0\le\int_0^L\big(f+f'(q+w\cdot T)\big)\,ds,\qquad q=\gamma\cdot T.
\]
For compactly supported \(f\) this shows that \(\nu=ds-Dq\) and \(\nu-w\cdot DT\) are nonnegative distributions. In particular \(\nu\) is a measure; cutoffs from zero to one and back give \(\nu((0,L))\le L+2\sup|\gamma|\). Testing both signs of each coordinate vector shows that \(T\) has bounded variation and one-sided endpoint traces. Integration by parts with \(f\) supported near just one endpoint, and shrinking that support, gives
\[
 q(0+)+w\cdot T(0+)\le0,\qquad q(L-)+w\cdot T(L-)\ge0 .
\]
Because the tangent traces have norm one, \(q(0+)\le-1\) and \(q(L-)\ge1\). Thus the radius decreases near the initial endpoint and increases near the final endpoint.

## 2. A horizon bound that accounts for the endpoints

Let \(H(\gamma)\) be the integral over sphere normals \(n\) of the number of intersections of \(\gamma\) with the plane \(x\cdot n=1\), counted in the curve parameter. Ghomi and Wenk [3, Proposition 7.5] prove that a spiral has horizon at most twice its length. Their interior argument applies to an open minimizer as follows.

At almost every interior point the tangent line avoids the open ball. The shortcut of [3, Lemma 2.3] replaces the part of the arc that enters the interior of \(\operatorname{conv}(\{\gamma(s)\}\cup B^3)\) by the chord to its first exit. This preserves the exterior condition and the convex hull. If the arc ends before exiting, the part inside this set can be dropped instead: its points are not extreme in the hull. In particular a tangent line directed into the open ball would yield a strictly shorter curve. By [3, Propositions 4.1 and 4.3], the planar cone unfolding preserves length and horizon and is locally convex with respect to the origin. The proof of local convexity replaces an indentation in a small angular sector by a chord and increases the radii along the corresponding original directions. It fixes the ends of the replaced subarc and does not require the whole curve to be closed.

The decomposition in [3, Lemma 5.3] now splits the unfolding into intervals of strictly monotone radius and a remaining set on which the radius derivative vanishes almost everywhere. The lower-radius end of each monotone interval is interior to the entire curve, by the endpoint signs in Section 1. At such an end the tangent of the piece is perpendicular to its radius, as in the interior case of that lemma: the piece lies between the circle of its lowest radius and the perpendicular supporting line. Oriented from this end, it is a spiral. On the remaining set the instantaneous horizon efficiency is \(4\sqrt{r^2-1}/r^2\le2\), by [3, Proposition 3.1]. Thus the total horizon is at most \(2L\). To apply the coarea formula away from the unit sphere, this reasoning may be applied to the dilated copy \((1+\eta)\gamma\): the same pieces remain spirals and the estimate becomes \(2(1+\eta)L\).

Let \(R_-,R_+\) be the endpoint radii and \(I\) the area of the intersection of their visibility caps on the unit sphere. In the dilated curve, every tangent plane has points of the curve strictly on both sides. There are at least two crossings if both endpoints are on the same side, and at least one otherwise. The normals for which the signs differ form the symmetric difference of the dilated endpoint caps. Integrating and letting \(\eta\downarrow0\), using cap areas \(2\pi(1-1/R_\pm)\), gives
\[
 L\ \ge\ 2\pi+\pi(1/R_-+1/R_+)+I.
 \tag{1}
\]

## 3. Finite certificate for the lower bound

Put the endpoints at \((u-t,c,0)\) and \((u+t,c,0)\) with \(u,t,c\ge0\), by a change of coordinates and reversal if needed. The axial projection visits \(-1\) and \(1\), so its total variation is at least
\[
 X=\max(2t,\ 2u+2,\ 4-2t).
\]
The perpendicular-plane projection is a closed curve whose hull contains the unit disk and \((c,0)\). Its length is bounded below by the perimeter of their convex hull. For \(c\le1\) this is \(Y=2\pi\); otherwise, putting \(z=\sqrt{c^2-1}\), it is \(Y=2\pi+2(z-\arctan z)\), from the two tangent segments and the remaining arc. Orthogonal decomposition gives \(L^2\ge X^2+Y^2\), and the two transverse coordinate variations separately give \(L^2\ge X^2+4(c+1)^2+16\). It follows that \(c,u,t\le5\) if \(L\le8.4\).

For \(c>1\) a spherical cap about the positive second axis is visible from both endpoints, with angular radius \(\vartheta\) determined by \(c\cos\vartheta-(u+t)\sin\vartheta=1\). At angles up to \(\vartheta\) this expression bounds both endpoint dot products below. With \(b=u+t\) this gives the exact lower estimate
\[
 I\ \ge\ 2\pi(1-\cos\vartheta),\qquad
 \cos\vartheta=\frac{c+b\sqrt{c^2+b^2-1}}{c^2+b^2}.
\]
In a parameter box with \(c_{\rm lo}>1\) use \(c_{\rm lo}\) and \(b_{\rm hi}=u_{\rm hi}+t_{\rm hi}\) for a common cap valid throughout that box. Otherwise use \(I\ge0\). The endpoint radii in (1) are \(\sqrt{c^2+(u\pm t)^2}\), bounded above on each box.

The verifier exhausts \([0,5]^3\) by bisection of the longest side. It excludes a box whenever one of the squared length bounds or (1) is strictly above the proposed cutoff (using only lower estimates for length). It uses integer arithmetic rounded outward; the arctangent is evaluated after the half-angle identity \(\arctan z=2\arctan(z/(1+\sqrt{1+z^2}))\). It excludes all 6322 leaves, at maximum depth 38. Thus no minimizer of length at most \(8.4\) exists.

## References and verification

1. S. R. Finch, [*Mathematical Constants*](https://lib.ysu.am/disciplines_bk/8d6a1692e567ede24330d574ac30044b.pdf#page=535), Cambridge University Press (2003), §8.11 and reference 26.
2. V. A. Zalgaller, [*Shortest inspection curves for a sphere*](https://www.mathnet.ru/eng/znsl1034), Zap. Nauchn. Sem. POMI **299** (2003), 87–108.
3. M. Ghomi and J. Wenk, [*Shortest closed curve to inspect a sphere*](https://ghomi.math.gatech.edu/Papers/sphere.pdf), J. Reine Angew. Math. **781** (2021), 57–84, §§2–7.

Run \(\texttt{node verify-lower.js}\) to check the numerical exclusion. No sampling assumption is used.
