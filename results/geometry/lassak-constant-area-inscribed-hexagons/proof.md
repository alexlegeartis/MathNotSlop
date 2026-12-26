# Lassak 2003: Constant-area inscribed affine-regular hexagons beyond ellipses and parallelograms

Two exact historical questions, one shared construction. Mathematical proof independently checked by an OpenAI Dot reviewer on December 26, 2026.

## Exact primary and scope

Marek Lassak, *Affine-regular hexagons of extreme areas inscribed in a centrally symmetric convex body*, Advances in Geometry 3 (2003), 45–51, DOI 10.1515/advg.2003.004. Official primary https://emis.de/ft/50634#page=4 printed p.48, immediately following the proof of Theorem 1 and before §2; author-uploaded full text https://www.researchgate.net/publication/244959566_Affine-Regular_Hexagons_of_Extreme_Areas_Inscribed_in_A_centrally_Symmetric_Convex_Body. Both statements appear on the same printed page.

(1) The author conjectures that an affine-regular hexagon "of the smallest possible area inscribed in M is always at most" \(3\sqrt3/(2\pi)\operatorname{Area}(M)\), with attainment restricted to ellipses. Here M is any centrally symmetric planar convex body, and inscribed explicitly means all vertices on its boundary. Affine-regular means a nonsingular affine image of a regular hexagon.
(2) The immediately following sentence notes constant area of all inscribed affine-regular hexagons for ellipses or parallelograms and asks "are there other bodies M with this property?"

The two questions are distinct from the p. 49 additional dodecagonal vertex-pair questions. No optimal replacement constant is asserted.

## Theorem

For every real \(0<\varepsilon<1/49\), let
\[
  z(t)=e^{it}+\varepsilon e^{-7it}\quad (t\in\mathbb R/2\pi\mathbb Z)
\]
in the complex plane. This parametrizes the boundary of a centrally symmetric real-analytic compact convex body \(M_\varepsilon\) of positive curvature, neither an ellipse nor a parallelogram. Every boundary-inscribed affine-regular hexagon \(H\) of this body is centered at the origin and has exactly
\[
  |H|=\frac{3\sqrt3}{2}(1-\varepsilon^2),\qquad
  |M_\varepsilon|=\pi(1-7\varepsilon^2).
\]
Consequently the minimum and maximum of all such areas coincide, and
\[
  \frac{\min_H|H|}{|M_\varepsilon|}
     =\frac{3\sqrt3}{2\pi}\frac{1-\varepsilon^2}{1-7\varepsilon^2}
     >\frac{3\sqrt3}{2\pi}.
\]
Thus question (1) is false even with analytic positive-curvature boundary arbitrarily close to a disk; question (2) is affirmative even in that class. For example epsilon=1/1000 is a strict, fully explicit witness.

### 1. Embedded strictly convex boundary

For complex vectors define \([a,b]=\Im(\overline a b)\). The factors of the two curves
\[
 z(t)=e^{it}(1+\varepsilon e^{-8it}),
 \quad z'(t)=ie^{it}(1-7\varepsilon e^{-8it})
\]
are nonzero by \(\varepsilon<1/49\) and each parenthetical factor stays in the open right half-plane. In particular both winding numbers about 0 are 1. Directly,
\[
 [z,z']=1-7\varepsilon^2-6\varepsilon\cos(8t)>0,
\]
since \(1-7\varepsilon^2-6\varepsilon=(1-7\varepsilon)(1+\varepsilon)>0\).
Thus the polar angle strictly increases by \(2\pi\) over a full period. The curve is injective modulo \(2\pi\), has all positive radial values, and bounds a compact star-shaped region with 0 in the interior.

The signed curvature numerator is
\[
 [z',z'']=1-343\varepsilon^2+42\varepsilon\cos(8t)
 \ge (1-49\varepsilon)(1+7\varepsilon)>0 .
\]
Thus the argument \(\tau(t)=\arg z'(t)\) increases strictly, by exactly \(2\pi\) in one period. For completeness, fix \(t_0\) and unit outward candidate normal \(n=-iz'(t_0)/|z'(t_0)|\). The derivative of the scalar \(g(t)=\Re(\overline n z(t))\) is \(-|z'(t)|\sin(\tau(t)-\tau(t_0))\). In the interval \(t_0<t<t_0+2\pi\) it is strictly negative until the unique tangent angle increment \(\pi\), then strictly positive. Since \(g(t_0+2\pi)=g(t_0)\), \(g(t)<g(t_0)\) for every other point. Each tangent line is therefore a unique supporting line for the convex hull of the curve. Conversely, every supporting direction occurs as one of these normals, because the tangent winds once. Every boundary point of the convex hull must belong to a supporting face, and all these faces are singletons on the curve. The convex hull therefore has exactly the stated curve as its boundary, is strictly convex, and has analytic positive curvature.

Central symmetry is immediate from \(z(t+\pi)=-z(t)\). More strongly \(z(t+\pi/4)=e^{i\pi/4}z(t)\), so the body has physical eightfold rotational symmetry. An ellipse with this rotation symmetry would be a circle (the defining positive-definite quadratic matrix commutes with the rotation). But \(|z(0)|=1+\varepsilon\), \(|z(\pi/8)|=1-\varepsilon\). It is not a circle, hence not an ellipse. Its strict convexity also excludes parallelograms.

### 2. A complete family of affine-regular hexagons

Put \(a=\pi/3\), \(\omega=e^{ia}\). Both \(\omega\) and \(\overline\omega=e^{-7ia}\) satisfy \(q^2-q+1=0\). Hence for every \(t\):
\[
 z(t+2a)=z(t+a)-z(t),\qquad z(t+3a)=-z(t).
\]
Write \(x=z(t)\), \(y=z(t+a)\). The six successive points are therefore
\[
 x,\ y,\ y-x,\ -x,\ -y,\ x-y,
\]
all in the curve. Their determinant is independent of \(t\):
\[
 \overline{x}y
 =\omega+\varepsilon^2\overline\omega
 +\varepsilon(\omega e^{8it}+\overline\omega e^{-8it}),
 \qquad [x,y]=\frac{\sqrt3}{2}(1-\varepsilon^2)>0.
\]
The cross terms are conjugates and thus real. The linear map taking the first two consecutive vertices of the standard unit regular hexagon \(1,\omega\) to \(x,y\) sends all its vertices to these six points, by the recurrence. The map is nonsingular, so each parameter \(t\) provides an affine-regular hexagon inscribed in the required boundary sense.

### 3. No missing inscribed hexagons: elementary translate lemma

If \(K\subset\mathbb R^2\) is strictly convex with nonempty interior and \(v\ne0\), then
\[
 |\partial K\cap(\partial K+v)|\le2 .
\]
Rotate coordinates so \(v=(b,0)\), \(b>0\). A horizontal section of \(K\) at height \(s\) strictly between the minimum and maximum heights is a segment \([\ell(s),r(s)]\). Its only boundary points on that line are the endpoints because strict convexity puts every nontrivial open chord in the interior. Moreover \(\ell\) is strictly convex and \(r\) strictly concave: for two distinct heights, the open segment joining the corresponding left endpoints is in the interior, yielding the strict convexity inequality; the right-endpoint argument is reversed. At the two extreme heights the section is a singleton, and a nonzero horizontal shift gives no boundary intersection. At an interior height a common boundary point must be \(r(s)=\ell(s)+b\); all other endpoint equalities are impossible. The function \(r-\ell\) is strictly concave and can equal \(b\) at no more than two heights, since three equal values violate strict concavity at the middle one. The lemma follows.

Now any nonsingular affine-regular hexagon is centrally symmetric around its affine center \(m\). If its six vertices lie on \(\partial M_\varepsilon\), then for every vertex \(p\) also \(2m-p\) is on the boundary. Central symmetry of \(M_\varepsilon\) gives \(p-2m\in\partial M_\varepsilon\), hence all six lie in \(\partial M_\varepsilon\cap(\partial M_\varepsilon+2m)\). The lemma forces \(m=0\).

Fix any vertex \(x=z(t)\) on such a centered hexagon. For either consecutive neighbor \(q\), the regular-hexagon identity implies \(q-x\in\partial M_\varepsilon\). Thus \(q\in\partial M_\varepsilon\cap(\partial M_\varepsilon+x)\). Since \(x\ne0\), the lemma gives at most two such points. The explicitly constructed two distinct neighbors \(z(t+a)\) and \(z(t-a)=z(t)-z(t+a)\) both satisfy this condition. These two choices give the same six-vertex set, in opposite oriented cyclic orders. No other hexagon occurs.

This argument proves the needed exhaustion directly, without depending on the literature's general inscribed-hexagon uniqueness theorem, whose direction formulation Lassak credits to his earlier references and Gołąb.

### 4. Exact areas and strict refutation

The hexagon consists of six triangular sectors from its center, with each signed determinant of consecutive vertices equal to \([x,y]>0\). Its Euclidean area is \(3[x,y]\). Green's theorem, using the positive winding orientation, gives the convex body area:
\[
 |M_\varepsilon|
 =\frac12\int_0^{2\pi}[z(t),z'(t)]\,dt
 =\pi(1-7\varepsilon^2).
\]
Both areas are positive in the stated epsilon range. Their quotient is the displayed exact ratio, larger than the conjectured disk/ellipse quotient because \(1-\varepsilon^2>1-7\varepsilon^2\). The relative excess is \(6\varepsilon^2/(1-7\varepsilon^2)\). The endpoint \(\varepsilon=1/49\) is unnecessary; no claim to a maximizer or best replacement constant.

Optional structural observation (not a separate source question): any integer \(m=6j+1\ge7\), \(z=e^{it}+\varepsilon e^{-mit}\), \(0<\varepsilon<1/m^2\), gives the same construction. Replace 7 by \(m\) throughout; signed curvature lower bound \((1-m^2\varepsilon)(1+m\varepsilon)>0\), ratio factor \((1-\varepsilon^2)/(1-m\varepsilon^2)\), rotational order \(m+1\). The smallest such \(m=7\) suffices for both historical questions.


## Related work and review

The primary article credits Besicovitch (1948) for existence, Gołąb (1932) for the prescribed-direction result, and Lassak (1989) for continuity and uniqueness formulations. The direct translate-intersection argument above is self-contained. Searches of the current literature and problem archives located no exact earlier resolution; this is not an absolute firstness claim. The proof was independently checked for winding, strict convexity, translate intersections, family exhaustion, and exact area calculations. OpenAI Dot developed the construction and proof; no numerical search or formal verification was required.

[LaTeX source](note.tex) · [PDF](note.pdf) · [Bibliography](refs.bib)

Part of [SLOP](https://mathnotslop.github.io/overview/), AI-led research on small and large open problems in mathematics at scale.

