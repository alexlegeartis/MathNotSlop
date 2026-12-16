# A Volume Bound for Folds of Regular Polygons with at Least Twelve Sides (2007)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** Every Alexandrov perimeter gluing of a unit-area regular polygon with at least twelve sides has volume \(<0.05573\), below the maximal square fold.

## Two matched caps

Work first with circumradius one, put \(m=\pi/n\), and parametrize the boundary of the polygon \(P\) by normalized arclength \(q(\theta)\), \(\theta\bmod 2\pi\). A gluing tree of degree at least three would glue at least three source boundary wedges at one point; each wedge has angle at least \(\pi-2m>2\pi/3\). Thus the gluing tree is a path, and by starting the parameter at one of its leaves the identification is \(q(\theta)\sim q(-\theta)\). The two poles are \(q(0),q(\pi)\). This is also the path class in [Demaine–Demaine–Lubiw–O'Rourke, §9](https://arxiv.org/pdf/cs/0007019#page=52).

Cut the original sheet along its straight pole chord. For a nonflat folding its two caps are embedded disks in \(\partial K\), where \(K\) is the folded convex hull. Their boundary identification has two parts: the outer arcs are paired by arclength and the common chord matches to itself pointwise. This does **not** suppose that the pole chord is a straight segment in space. For planar calculations reflect the second cap. The two planar arc parametrizations are then
\[
 q_+(\theta)=q(\theta),\qquad q_-(\theta)=\overline{q(-\theta)},\qquad 0\le\theta\le\pi.
\]
Let \(f_\pm\) be the folding maps on these planar caps; paired boundary points have identical images. Each \(f_\pm\) is 1-Lipschitz for Euclidean distance, because the cap is convex and its straight chords are available length paths on the sheet.

Each cap has a Euclidean triangulation containing all folds and with vertices only on its boundary. Indeed, triangulate the true spatial facets using their own vertices. Pullbacks of the spatial edges are straight in the sheet away from the seam: they are locally minimizing straight arcs in the flat intrinsic chart. No true spatial vertex can lift to the sheet interior, since at a genuine vertex the cone angle is strictly less than \(2\pi\). There are finitely many pullback segments. At a nonsingular seam point use the two half-disks glued to form a flat chart; at a spatial vertex use the finite Euclidean sectors of its metric cone. Each incident spatial edge is distance minimizing up to the vertex, so in this cone it is a radial segment (its length to the apex equals the radial distance). Thus the pullback is locally a finite collection of straight pieces everywhere, and compactness gives finiteness. Cutting along the pole chord adds only endpoints on the cap boundary; the remaining regions are cut by noncrossing chords. Triangulate these regions without interior vertices. Every resulting triangle is mapped isometrically by \(f_\pm\). The two triangulations need not have the same boundary marks: every mark is paired to a point on the other boundary, not necessarily a vertex of the other triangulation.

## Planar comparisons

Identify \(\mathbb R^2\) with \(\mathbb C\) and let \(D=\{re^{i\theta}:0\le r\le1,\ 0\le\theta\le\pi\}\). On each side, \(q(\theta)\) is the linear interpolation of its two circumcircle endpoints. The interpolation remainder for the unit circle, whose second derivative has norm one, gives
\[
 |q_\pm(\theta)-e^{i\theta}|\le m^2/2.
\]
For example this follows by applying the scalar second derivative remainder to each directional projection and then taking the supremum over unit vectors. In side-centered coordinates, with offset \(u\in[-m,m]\), an arc representative is \(e^{i\theta_j}(\cos m+i u\sin m/m)\), hence its radius \(\rho\) is in \([\cos m,1]\). Its polar angle differs from its arclength angle by at most \(7m^3/50\) when \(m\le1/4\). Set \(k=\tan m/m\). The elementary bounds
\[
 \frac{\tan m}{m}
 \le\frac{1-m^2/6+m^4/120}{1-m^2/2}
 \le 1+\frac7{20}m^2.
\]
give \(k\le327/320\) (the last comparison is \(m^2(1-11m^2)/60\ge0\)). The function \(h(u)=\arctan(ku)-u\) vanishes at \(-m,0,m\), and
\[
 h'''(u)=-2k^3\frac{1-3k^2u^2}{(1+k^2u^2)^3},\qquad |h'''(u)|\le 2k^3
 \quad(|u|\le m).
\]
The quadratic interpolation remainder on those three nodes therefore bounds \(|h(u)|\) by \(k^3|u|(m^2-u^2)/3\le2k^3m^3/(9\sqrt3)<7m^3/50\). The final rational squared comparison is in the verifier. This is the claimed polar-angle bound for both \(q_\pm\).

It follows that for paired arc representatives their Euclidean discrepancy is bounded by
\[
 E=m^2\sqrt{\tfrac14+\tfrac{49}{625}m^2}.
\]
Use the squared polar distance identity
\[
 |a-b|^2=(\rho_a-\rho_b)^2+4\rho_a\rho_b\sin^2((\arg a-\arg b)/2).
\]
The two radii differ by at most \(m^2/2\), and their angles differ by at most \(7m^3/25\); use \(2|\sin(x/2)|\le|x|\). The same bound \(E\) holds on the base by linear interpolation. At the two poles the representatives are reflections with the same radius, so each difference is at most \(7m^3/25\). In particular the difference of the chord midpoints \(O_\pm=(q_\pm(0)+q_\pm(\pi))/2\) has bound \(E_0=7m^3/25\) for odd \(n\) and \(E_0=0\) for even \(n\), because central symmetry then gives both midpoints zero.

Define maps from \(D\) onto the planar caps:
\[
 A_\pm(re^{i\theta})=(1-r)O_\pm+rq_\pm(\theta).
\]
They are homeomorphisms by convexity: the pole chord intersects \(P\) precisely between its ends, and every inward ray from its midpoint meets the outer cap arc once. On the base these are the same interpolation in the two corresponding polar half-axes, and on the arc they have matched parameters. Pointwise,
\[
 |A_\pm(x)-x|\le m^2/2,\quad
 |A_+(x)-A_-(x)|\le rE+(1-r)E_0.
\]
They are Lipschitz, and in a radial orthonormal frame their two derivative lengths are bounded by \(1+m^2/2\) and \(\sin m/m\le1\): use \(|O_\pm|\le m^2/2\) and their piecewise side derivative. Put \(B=1+m^2/2+m^4/8\) for odd \(n\) and \(B=1\) for even \(n\) by \(O_\pm=0\); then half the squared Frobenius norm of \(DA_\pm\) is at most \(B\).

For any two corresponding arc marks \(a,b\), write \(d_\pm(a,b)\) for their planar distances in the two caps and \(\zeta_a,\zeta_b\) for the ideal unit circle points. The same polar identity gives the one-sided squared-distance comparison
\[
 d_+(a,b)^2-d_-(a,b)^2
 \le m^2|\zeta_a-\zeta_b|^2+\tfrac{28}{25}m^3+\tfrac14m^4. \tag{1}
\]
Indeed the difference of radius products is at most \(1-\cos^2m\le m^2\), and the squared radial difference on the plus side is at most \(m^4/4\). The angular differences on each side differ from the ideal angular difference by at most \(7m^3/25\); \(\sin^2(x/2)\) has derivative of absolute value at most \(1/2\), so the two angular errors contribute at most \(4(7m^3/25)\). For any base mark \(a\), express it as a convex combination of the corresponding poles and let \(\zeta_a\) be a random ideal pole with these weights. For arc marks keep \(\zeta_a\) deterministic. Then (1) extends to any two different marks, with \(|\zeta_a-\zeta_b|^2\) replaced by its expectation under independent choices. This follows by expanding the squared distance between means: the within-mark planar variances for pole mixtures cancel in the difference, since the relevant pole chord lengths on the two caps are identical.

## A barycentric thickness estimate

Fix \(x_0=re^{i\theta}\in D\) and put \(x_\pm=A_\pm(x_0)\), \(X_\pm=f_\pm(x_\pm)\). Write \(x_+\) using weights \(\lambda_i\) in its plus triangle and \(x_-\) using weights \(\mu_j\) in its minus triangle. Let \(\widetilde x_-\) instead use the same \(\mu_j\) with those minus vertices' paired plus representatives. The pairs are well defined because all the triangulation vertices are boundary vertices. Write \(P_i,P_j\) for their spatial images. Distances between vertices of either chosen triangle are exactly their original planar triangle distances. For cross pairs, the spatial squared distance is at most their squared planar distance in the plus cap, by its straight chord.

The variance identity, first in space and then in the plus plane, now gives
\[
 \begin{aligned}
 |X_+-X_-|^2
 &=\sum_{ij}\lambda_i\mu_j|P_i-P_j|^2
  -\sum_{i<i'}\lambda_i\lambda_{i'}|P_i-P_{i'}|^2
  -\sum_{j<j'}\mu_j\mu_{j'}|P_j-P_{j'}|^2\\
 &\le |x_+-\widetilde x_-|^2
   +\sum_{j<j'}\mu_j\mu_{j'}(d_+(j,j')^2-d_-(j,j')^2).
 \end{aligned} \tag{2}
\]
Indeed only the minus-triangle within-pair term uses squared distances that may differ from the corresponding plus numbers; the cross-pair term is bounded above by the corresponding plus term. Also \(|\widetilde x_- -x_-|\le E\) by the matched-vertex discrepancy, and \(|x_+-x_-|\le rE+(1-r)E_0\). Crucially this discrepancy is paid as a square in (2), not an additive correction to \(|X_+-X_-|\).

There are at most three nonzero \(\mu_j\), so \(\sum_{j<j'}\mu_j\mu_{j'}\le1/3\). The ideal squared distances from (1) contribute at most \(1-|\bar\zeta|^2\), where \(\bar\zeta=\sum_j\mu_j\mathbb E\zeta_j\): this is the full variance of the unit-circle mixture, with only nonnegative within-label terms omitted. Since \(|\bar\zeta-x_-|\le m^2/2\) by the pointwise circle approximation and its extension to base marks, \(|\bar\zeta-x_0|\le m^2\), so \(1-|\bar\zeta|^2\le1-r^2+2rm^2\). This last inequality also holds when \(r<m^2\), since then its right-hand side is at least one. Thus
\[
 |X_+(x_0)-X_-(x_0)|\le m\sqrt{A(r)},\qquad
 A(r)=1-r^2+\tfrac{28}{75}m+(2r+\tfrac1{12})m^2
   +\frac{((1+r)E+(1-r)E_0)^2}{m^2}. \tag{3}
\]

## From thickness to volume

The straight segment interpolation
\[
 \Phi(x,u)=(1-u)X_+(x)+u X_-(x),\quad (x,u)\in D\times[0,1],
\]
is Lipschitz and takes values in \(K\). It is onto: the two end disks are homeomorphisms onto the two boundary caps of \(K\), and on the lateral boundary the matching maps coincide. Thus \(\Phi|_{\partial(D\times[0,1])}\) has degree \(\pm1\) onto \(\partial K\) (collapse the lateral intervals, then use the parametrization of the doubled disk). If an interior point were omitted, radial projection away from that point would extend this degree-\(\pm1\) boundary map across the three-ball, impossible. In the flat case the volume is zero and there is nothing to show.

By nonexpansion \(f_\pm\), the two directional derivative lengths of \(X_\pm\) in the radial frame obey the same bounds as \(A_\pm\), almost everywhere. This follows also directly from difference quotients, so no preimage-measure assumption about the crease graph is needed. The horizontal area derivative of \(\Phi\) is at most half the squared Frobenius norm of its interpolated horizontal derivative, hence at most \(B\) by convexity of squared norm. Its \(u\)-derivative has norm bounded by (3). The area formula for a Lipschitz map in dimension three now gives \(V_{\rm raw}\le\int|\det D\Phi|\).

Let \(\pi(1-2m^2/3)\) denote the lower bound on the original area given by \(\frac n2\sin(2m)\ge\pi(1-2m^2/3)\). The area of \(D\) is \(\pi/2\), and its radial distribution has density \(2r\). The rescaled volume consequently satisfies
\[
 V_{\rm unit}\ \le\ 
 \frac{Bm}{2\sqrt{\pi(1-2m^2/3)^3}}
     \int_0^1 2r \sqrt{A(r)}\,dr. \tag{4}
\]
For each parity all the factors of this bound are constant or increasing in \(m\in(0,1/4]\): in (3) use the nonnegative, increasing sum \((1+r)E/m+(1-r)E_0/m\) inside the square. Thus it suffices to bound (4) at \(m=\pi/14\) for even \(n\) and at \(m=\pi/15\) for odd \(n\).

To enclose the integral define \(C=1+28m/75+25m^2/12+4E^2/m^2\). As \(E_0\le E\), one has \(A(r)\le C-r^2\). The mean of \(\sqrt{C-r^2}\) is \(\frac23(C^{3/2}-(C-1)^{3/2})\). For even \(n\) retain more radial dependence: \(E_0=0\) gives
\[
 C-r^2-A(r)\ge (1-r)L,\qquad L=2m^2+3E^2/m^2,
\]
since \(4-(1+r)^2=(1-r)(3+r)\). Hence \(\sqrt{A(r)}\le\sqrt{C-r^2}-(1-r)L/(2\sqrt C)\). Averaging subtracts \(L/(6\sqrt C)\) from the preceding upper bound on the mean.

With the rational bounds \(333/106<\pi<355/113\), the directed rational replay [verify_cap_variance_tail.py](verify_cap_variance_tail.py) evaluates the even estimate at \(m=355/(113\cdot14)\) and the odd estimate at \(m=355/(113\cdot15)\), substituting \(\pi>333/106\) in the denominator. The exact upper estimates are less than \(0.05472\) and \(0.05215\), respectively. This proves the theorem for every \(n\ge14\).

## The 13-gon using the common boundary

In the odd case set \(R=1+m^2/2\) and \(L=\sqrt{R^2+m+m^2/2}\). For either \(A_\pm\), the off-diagonal entry of its derivative Gram matrix in the radial frame has absolute value at most \(m+m^2/2\): it is \((q_\pm-O_\pm)\cdot q'_\pm\), with \(|q_\pm\cdot q'_\pm|\le\sin m\) in side coordinates and \(|O_\pm\cdot q'_\pm|\le m^2/2\). The diagonal entries are at most \(R^2,1\), so the largest Gram eigenvalue is at most \(L^2\) by the row-sum bound. Thus \(A_\pm\) and \(X_\pm\) are \(L\)-Lipschitz on the convex half-disk (or directly integrate the piecewise derivative on each segment). Along each radial line they are \(R\)-Lipschitz. The two folded maps agree on the base and on the arc. Comparing to the same base projection \(r\cos\theta\) or to the same radial arc point gives the two additional bounds
\[
 |X_+-X_-|\le 2Lr\sin\theta,\qquad |X_+-X_-|\le 2R(1-r).
\]
Use the minimum of these and (3) in the volume Jacobian integral. Writing \(s=2\theta/\pi\) and using symmetry, the revised bound is
\[
 \frac{B}{2\sqrt{\pi(1-2m^2/3)^3}}
 \int_0^1\!\!\int_0^1 2r
   \min\{\,m\sqrt{A(r)},\,2Lr\sin(\pi s/2),\,2R(1-r)\,\}\,dr\,ds.
\]
Again this is monotone in \(m\) for fixed parity: the integrand is a minimum of increasing nonnegative functions of \(m\). For \(n=13\) use \(m\le355/(113\cdot13)\); this remains below \(1/4\). The supplied verifier takes a uniform \(200\)-by-\(200\) mesh of the \((r,s)\)-square. It bounds the three functions separately over each cell. For the first, use the left radius in \(1-r^2\) and the right in each increasing part, using \(E\ge E_0\). For the second use both right endpoints and the rational Taylor upper bound \(z-z^3/6+z^5/120\) with \(z=355s/(226)\). The polynomial is increasing on \([0,355/226]\) because its derivative decreases and is positive even at \(355/226\). For the third use just the left radius. Integrate the weight \(2r\) on each cell exactly. With directed rational square roots, this finite sum gives upper bound \(<0.05554<0.05584\). Together with §4 it proves the statement for all \(n\ge13\).

## The 12-gon using even symmetry and an averaged shear

For this step \(m=\pi/12<2/7\). The polar-angle estimates in §2 remain valid up to \(m=2/7\): one still has \(1-11m^2>0\), \(k\le36/35\), and \((36/35)^6(4/243)<(7/50)^2\). Put \(a=\cos m,\ b=\sin m/m\), and keep \(E\) from §2 with \(E_0=0\). Since \(O_\pm=0\), \(|x_--x_0|\le rm^2/2\) in (2), hence \(|\bar\zeta-x_0|\le(1+r)m^2/2\). This improves \(A(r)\) to
\[
 A_{\mathrm{ev}}(r)=1-r^2+\frac{28}{75}m+
       (r+r^2+\tfrac1{12})m^2+\big((1+r)E/m\big)^2. \tag{5}
\]
In the even case the radial derivative bound is 1 and the operator norm bound is \(L=\sqrt{1+m}\) by the same Gram argument as in §5. Thus the base and arc bounds now give \(2Lr\sin\theta\) and \(2(1-r)\).

Here is an additional improvement to the base estimate when \(r\le a\). Rotate each planar cap about the origin, independently for this estimate, so that both bases become the same horizontal segment \([-\rho_0,\rho_0]\), where \(\rho_0=|q_\pm(0)|\ge a\). These rotations have angular sizes at most \(7m^3/50\), and the rotated arc representatives \(\widetilde q_\pm\) have mutual discrepancy at most \(E+e\), where \(e=7m^3/25\), and imaginary component of absolute value at most \(\sin\theta+e\). In the two aligned frames, use as the common base point the mean of the real parts of the planar cap points \(r\widetilde q_\pm(\theta)\). Its absolute coordinate is \(\le r\le a\le\rho_0\), so it lies on the common segment. Nonexpansion from that matched base point gives
\[
 |X_+-X_-|\le
 2r\sqrt{(\sin\theta+e)^2+(E+e)^2/4}\qquad(r\le a).
\]
Let \(W(r,\theta)\) be the minimum of \(m\sqrt{A_{\mathrm{ev}}(r)}\), the base and arc bounds above, and this improved base bound when \(r\le a\). It is symmetric under \(\theta\mapsto\pi-\theta\) and increasing in \(\theta\) on \([0,\pi/2]\) at each fixed \(r\).

For the horizontal area derivative use the following cancellation rather than the Frobenius bound. In each cap's side frame write the arc representative \(q_\pm=a n_\pm+b u_\pm v_\pm\), with outward radial normal \(n_\pm\), forward side tangent \(v_\pm\), and signed arclength angle from that side's center \(u_\pm\in[-m,m]\). Then \(q_\pm'=b v_\pm\) away from the side endpoints. Replace the horizontal radial derivative of the segment sweep by itself minus \(w=(u_++u_-)/2\) times the horizontal unit angular derivative; this does not change the horizontal wedge. Each cap radial derivative after the same subtraction has norm at most
\(\sqrt{a^2+b^2(u_+-u_-)^2/4}\), by applying the cap's isometric or nonexpanding derivative to \(q_\pm-w q_\pm'\). The angular derivatives have norm at most \(b\), so the horizontal area factor of the interpolated sweep is at most
\[
 b\sqrt{a^2+b^2(u_+-u_-)^2/4}
 \ \le\ ba+\frac{b^3}{8a}(u_+-u_-)^2. \tag{6}
\]
For rigor, the radial maps are local diffeomorphisms in their finitely many open side sectors away from the origin (the determinant in the polar orthonormal frame is \(ab>0\)), so inverse images of the planar crease segments are null. On the remaining set the derivative of the cap folding is an isometry on its triangle. The same bound also follows from contraction wherever those derivatives exist.

On every period of length \(2m\), \(u_+,u_-\) are sawtooth functions of slope 1 with a common range \([-m,m]\) and possibly different phases. If their phase difference modulo \(2m\) is \(h\in[0,2m)\), their difference takes the values \(h\) and \(h-2m\), on fractions \(1-h/(2m)\) and \(h/(2m)\) of each period. Its mean square is \(h(2m-h)\le m^2\). Thus the angular integral of (6) times \(W\) is bounded by the sum of \(ba\) times the ordinary integral of \(W\) and \(b^3m^2/(8a)\) times the upper integral formed by replacing \(W\) on each period by its supremum. Since \([0,\pi]\) has six period intervals and \(W\) is symmetric, for the latter integral it is enough to use the three right endpoints of the equal-length intervals on \([0,\pi/2]\). This argument does not assume that \(W\) and the phase difference are independent.

After averaging over the half-disk's radial density \(2r\), divide this upper mean by \(2\sqrt{\pi(1-2m^2/3)^3}\) as in (4). The supplied verifier uses the same cellwise upper bounds as §5, with the improved base bound only in cells whose right radius is \(\le 1-m_{\rm upper}^2/2\le a\). It uses 900 radial and 900 angular subintervals. All trigonometric coefficients use the indicated rational Taylor upper/lower bounds with \(333/106<\pi<355/113\); the mesh maxima are rounded upward to a rational grid and integrated with exact weights. The final rational estimate is \(<0.05573<0.05584\), giving the stated uniform threshold \(n\ge12\).

## References and scope

1. M. Kano, M.-J. P. Ruiz, and J. Urrutia, [*Jin Akiyama: A Friend and His Mathematics*](https://doi.org/10.1007/s00373-007-0720-5), Graphs and Combinatorics 23 (2007), 1–39, §3.3.
2. E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes*](https://erikdemaine.org/papers/AleksTR/), Smith College Technical Report 069, 2000, §9.
3. A. Kravatskiy, [*The Maximum Volume Folded from a Square*](https://mathnotslop.github.io/notes/unit-square-max-volume-fold/), 2026.

The estimate holds for regular polygons only and does not use a classification of their crease patterns. Together with the separate comparisons through the octagon, it leaves the three side counts \(9,10,11\).

## AI disclosure

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the proof and rational checker. **AI review:** An independent OpenAI Dot review checked the planar and spatial variance comparison, the degree argument, and the rational constants.
