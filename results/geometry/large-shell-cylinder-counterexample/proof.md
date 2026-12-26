# Böröczky–Böröczky–Schütt–Wintsche: large spherical shells are not minimized by cylinders, for any of the three functionals

Independent mathematical and source review completed December 26, 2026. One compound original conjecture is refuted in full: same explicit family beats (separately) volume, surface area and mean width of EVERY admissible right cylinder with unit ball base for all sufficiently large r, in EVERY dimension d≥3, even origin-symmetric. d=2 explicit triangle already classical Hajós-type, no extra novelty claim. No claim exact minimizers.

## Primary Source and Related Work
K. Böröczky, K. J. Böröczky, C. Schütt, G. Wintsche, **Convex Bodies of Minimal Volume, Surface Area and Mean Width with Respect to Thin Shells**, Canadian J. Math. 60 (2008), 3–32, DOI10.4153/CJM-2008-001-x. Exact printed p4 §2, primary
https://www.cambridge.org/core/services/aop-cambridge-core/content/view/72D8B1428A394D2427255DF8D2A049F3/S0008414X00018782a.pdf/convex-bodies-of-minimal-volume-surface-area-and-mean-width-with-respect-to-thin-shells.pdf#page=2
also author PDF https://www.renyi.hu/~carlos/radiusasymp.pdf#page=2 ;
excerpt (under 25 words): “if r is reasonably large, then it is conjectured that all extremal convex bodies are right cylinders whose bases are unit (n−1)-balls.” Definitions immediately preceding: F_r^n all compact convex bodies containing unit B^n with all extreme points at distance≥r from origin, none required symmetric. P_r^n,Q_r^n,W_r^n minimize volume, surface area, mean width. We disprove all three minimization possibilities simultaneously, for all sufficiently large r (threshold depends on fixed dimension). Authors' proved small-r asymptotic theorem remains intact.

Earlier explicit same 3D suggestion in Böröczky–Böröczky–Wintsche, **Typical faces of extremal polytopes with respect to a thin three-dimensional shell**, Periodica Math. Hungar. 53 (2006), 83–102, DOI10.1007/s10998-006-0023-2, author manuscript dated Oct11 2007 PDF p4: https://www.renyi.hu/~carlos/radiustyp.pdf#page=4 . It says possibly all P_r,Q_r,W_r circular cylinders if r large. Use 2008 explicit all-dimensional conjecture as primary; mention 2006 earlier 3D published paper, author manuscript date caveat. The 2005 ESI preprint no.1693 is https://www.mat.univie.ac.at/~esiprpr/esi1693.pdf; indexed first pages dated Oct7 2005; web PDF literal search “cylinders” no hit, direct PDF download returned HTTP404 for the indexed ESI source, alternate ESI404, and author journal mirror403, so no complete 2005 text verification; no earlier exact posing claim unless confirmed. Ancient planar Hajós result gives natural 3-vertex competitor, explicitly credited as known approach. Earlier 2007 Böröczky shell theorem is for specific small radii; does not decide large cylinder.

Pre-full-proof actual main README 820187 bytes and full official LTS92071 rows exact source title/DOI/subject zero (one unrelated shellability MO false hit). Prior geometry ledger no “shell cylinder”; related geom26-260 pending audit covers different small-r extrema. Targeted modern search and archive queries exact DOI, authors, shell cylinder conjecture incl TrueTuring and omega blueprint paths, aiXiv, Zenodo, EulerSolve, ProbXiv and Hexagon no matching solution. Direct paired prior query after previous shell candidate: ProbXiv author search returned unrelated log-BM/monochromatic lines; DataCite exact Böröczky + shell/mean-width yielded single unrelated crystal order DOI10.5281/zenodo.24420224. Earlier direct title searches timed out, so no inaccessible archive completeness claim. Prior Hoehner–Ledford2023 arXiv2205.09096 weighted edge-curvature is fixed vertex caps, unrelated. No absolute historical firstness. 
Chronology: quick complementary-cap idea conceived after reading source for prior shell problem; actual current main/LTS focused on both shell questions before first substantive proof and rechecked specifically after idea before complete proof. No earlier matching solution discovered.

## 1. Statement and feasible lifts
Write ambient d≥3, m=d−1≥2, p=m−1=d−2. Let B^m be the unit ball in horizontal R^m, and let dσ be normalized surface probability measure on S^p. Choose nonzero real harmonic Y of odd degree ℓ≥3 on S^p (e.g. restriction of Re(x_1+i x_2)^3), and f=εY for sufficiently small fixed ε>0. It has mean zero, f(-w)=-f(w), and ∫|∇f|²=ℓ(ℓ+p−1)∫f²>p∫f². Choose ε small enough that h_±=1±f>0 and ∇²h_±+h_± I positive definite, hence support functions of C^∞ strictly convex positive-curvature A_+,A_-⊂R^m, both containing 0, with A_-=-A_+. The Minkowski mean (A_++A_-)/2 is exactly B^m.

At w∈S^p their unique support points are
 x_±(w)=(1±f(w))w ± ∇f(w).
In particular |x_+|²−|x_-|²=4f(w). For sufficiently large r (larger than all cap norms plus room for z_±>1), define z_±(w)=√(r²−|x_±(w)|²), and the actual lifted body
\[
 K_r=\operatorname{conv}\big(\{(x_+(w), z_+(w)):w\in S^p\}
 \cup\{(x_-(w),-z_-(w)):w\in S^p\}\big).
\]
The two compact generating surfaces lie on rS^{d-1}, and every extreme point of their convex hull belongs to the compact generating set by Carathéodory (a nontrivial convex combination cannot be extreme). Hence all extreme points have norm exactly r. A_-=-A_+ gives K_r=-K_r.

To show B^d⊂K_r, for any horizontal w fix its two support points and project onto (w,e_d) plane. They have coordinates
 a=(1+f,z_+), b=(1-f,-z_-).
With Z=z_++z_->0, we have z_-−z_+=4f/Z. The line through a,b has positive-outward-horizontal signed distance
\[
 \frac{(1+f)z_-+(1-f)z_+}{\sqrt{Z²+4f²}}
 =\frac{Z+4f²/Z}{\sqrt{Z²+4f²}}
 =\sqrt{1+4f²/Z²}\ge1 .
\]
For unit u=(cosθ w,sinθ), θ∈[-π/2,π/2], the maximum of its dot products with a,b is ≥1. Indeed at vertical endpoints it equals z_±>1; at unique tie (normal pointing toward positive horizontal right) it equals the displayed distance≥1. On either interval between these points the support is a single sinusoid a·u or b·u, is positive throughout (segment meets z=0 with positive horizontal coordinate 1+ convex combination of ±f), hence its second derivative is its negative and it is concave. Its minimum is at interval endpoints. This covers all unit directions (vertical also included), so h_{K_r}≥1 everywhere. Thus K_r∈F_r^d exactly, no approximate inner ball.

Any right cylinder with unit (d−1)-ball bases containing B^d must have axis passing through 0, because perpendicular projection of B^d is unit B^(d−1), forcing equal projected centers. Its end heights a and −b satisfy a,b≥1 and extreme points at both rims yield a,b≥sqrt(r²−1). Thus up to rotation it contains the centered cylinder
 C_r=B^m×[-sqrt(r²−1),sqrt(r²−1)].
All three functionals monotone under inclusion, so enough beat C_r.

## 2. Compare volume/surface with the ideal vertical frustum
Let
 L_r=conv(A_+×{r}, A_-×{-r}) .
Its cross section at height z=-r+2rt, 0≤t≤1, is A_t=(1−t)A_-+t A_+, with support h_t=1+(2t−1)f. Let Π=conv(A_+∪A_-) the common horizontal projection of K_r,L_r; it is bounded independently of r. Since z_±=r+O(r^-1) uniformly in w, one has mutual inclusions
 K_r⊂L_r+[-δ,δ]e_d, L_r⊂K_r+[-δ,δ]e_d,
 δ=O(r^-1).
The first follows generator-by-generator; for converse note L_r is hull of the horizontal lifts of the boundary generators (hull of each ∂A_± is A_±), then same matching points. For any convex body X, adding this vertical segment increases volume by exactly 2δ V_m(P X), by Fubini adding the same length to each nonempty vertical interval. It increases surface area by exactly 2δ S_m(P X), since apply volume identity to X+uB^d and differentiate in u at 0 using the Steiner first derivative and P(X+u B)=P X+uB^m. Surface area monotonicity follows Cauchy projection formula. Applying mutual inclusions,
 V_d(K_r)=V_d(L_r)+O(r^-1), S_d(K_r)=S_d(L_r)+O(r^-1).
The extrusion proof avoids a potentially O(1) Hausdorff surface-area error from elongation.

For fixed t, the mean width of A_t is the unit ball’s, since ∫f=0. Urysohn gives V_m(A_t)<κ_m for t≠1/2, since only translated balls attain equality and Y degree≥3 cannot be a translation harmonic. For m≥3, analogous strict S_m(A_t)<S_m(B^m) follows the generalized Urysohn intrinsic-volume inequalities (Alexandrov–Fenchel, equality only balls up to translation for intrinsic volume index≥2). Here is a self-contained small-amplitude verification avoiding the need to cite general equality. Set s=2t−1, Q=∇²f+f I_p, A=area(S^p) and use unnormalized spherical area measure dω for the next calculations. Q is O(ε) with smooth fixed Y. S_m(A_t)=∫det(I+sQ), V_m(A_t)=1/m∫(1+s f)det(I+sQ). The linear terms integrate to 0; integrated quadratic determinant term
\[
 \int \sigma_2(Q)=\frac{p-1}{2}\left(p\int f^2-\int|\nabla f|^2\right)
\]
by expanding traces and Bochner identity ∫((Δf)^2−|∇²f|²)=(p−1)∫|∇f|² on S^p. Volume coefficient after including f trQ and dividing by m=p+1 is 1/2 times same bracket. Remainder is O(|s|³ ε³) uniformly |s|≤1, a finite-degree polynomial from determinant. For fixed Y and sufficiently small ε, strict negative quadratic dominates whenever s≠0; for m=2 surface determinant size1, S_2(A_t)=2π exactly. This proves all necessary strict inequalities in the restricted positive-curvature family directly.

Fubini now gives V_d(L_r)=2r∫_0^1 V_m(A_t)dt. The integral is strictly smaller than κ_m, so V_d(K_r)<V_d(C_r)=2√(r²−1)κ_m for all sufficiently large r.

## 3. Surface area, including d=3 exact next term
The two horizontal caps of L_r have total (d−1)-area V_m(A_+)+V_m(A_-). Parametrize lateral boundary by (w,z) with
 X(w,z)=(h_t(w)w+∇h_t(w),z), t=(z+r)/(2r).
Each horizontal level is smooth strictly convex, and this parametrization is bijective there, with positive tangential differential Q_t=∇² h_t+h_t I on T_w S^p. Derivative wrt z is e_d+horizontal derivative, whose normal component in direction w is ∂_z h_t=f/r. Its horizontal tangential part is in span of w-derivatives, so the area Jacobian is det Q_t sqrt(1+f(w)²/r²). Thus
\[
 S_d(L_r)=V_m(A_+)+V_m(A_-)
   + 2r\int_0^1\int_{S^p} \det Q_t \sqrt{1+f^2/r^2}\,dω\,dt
 = V_m(A_+)+V_m(A_-)+2r\int_0^1 S_m(A_t)dt+O(r^{-1}).
\]
Bound uniform from compact fixed support family. For m≥3, strict preceding surface inequality implies leading coefficient smaller than 2S_m(B^m), and thus S_d(K_r)<S_d(C_r)=2κ_m+2√(r²−1)S_m(B^m).

For m=2 (d=3), S_2(A_t)=2π constant. In fact integration over t cancels linear f+f'' in detQ_t, so side area exactly 2r∫_0^{2π}√(1+f²/r²)dφ=4πr+O(r^-1). Cap areas sum
\[
 V_2(A_+)+V_2(A_-)=2π+\int_0^{2π}(f²-(f')²)dφ<2π .
\]
Consequently the strict O(1) reduction in cap area dominates O(1/r) errors, proving the surface-area comparison also for d=3.

## 4. Mean width of the ACTUAL lifted hull, including switching directions
In the following integrate w with normalized σ on S^p. A uniform unit direction in R^d is u=(a w,s), a=√(1−s²), s∈[-1,1], with density c_d p_d(s), c_d=Γ(d/2)/(√πΓ((d−1)/2)), p_d(s)=(1−s²)^((d−3)/2), independent uniform w. Thus M(K)=2c_d∫_{−1}^1 p_d(s)∫ h_K(a w,s)dσ(w)ds.

Define the two cap support functions T_+(s,w), T_-(s,w) by taking maximum over respective compact lifted boundary. Uniform bounded shape and square-root Taylor give
\[
 T_\pm(s,w)=\pm r s+
 \max_{x\in\partial A_\pm}\{a\langle w,x\rangle\mp s |x|²/(2r)\}
 +O(|s|r^{-3}),
\]
in particular T_+−T_-=2rs+2a f(w)+O(|s|/r) uniformly. At every fixed |s|<1 and w, a>0, the unperturbed maximum has unique point x_±(w). A maximizer of the perturbed functional converges to it by compactness, and upper/lower testing at these points yields the exact first-order coefficient:
\[
 T_\pm(s,w)=\pm rs+a h_\pm(w)\mp \frac{s}{2r}|x_\pm(w)|²+o(r^{-1}).
\]
The first-order discrepancy multiplied by r is uniformly bounded in (s,w), since the penalty bounded by C|s|/r. Thus dominated convergence for each half-sphere justifies integral expansion, notwithstanding the endpoints s=±1 where a=0 (null). No unwarranted uniform differentiability at the poles is used.

Initially use T_+ for s≥0 and T_- for s<0 as baseline. Integrals longitudinal term 4c_d r/(d−1), horizontal term 4c_d∫_0^1 a p_d ds, from h_++h_-=2. Height-loss term is
\[
 -\frac{c_d}{r(d-1)}\int(|x_+|²+|x_-|²)dσ
 =-\frac{2c_d}{r(d-1)}
    \left(1+\int(f²+|\nabla f|²)dσ\right)
\]
since ∫_0^1 s p_d(s)ds=1/(d−1), plus o(r^-1).

True h_{K_r}=max(T_+,T_-). Their difference Δ as above means the true choice can differ from sign(s) choice only for |s|≤(∥f∥∞+1)/r once r large. Substitute s=τ/r in this strip. Uniformly for bounded τ and all w, a=1+O(r^-2), Δ=2(τ+f(w))+O(r^-2), p_d(τ/r)=1+O(r^-2). The excess is (-Δ)_+ for τ≥0 and (Δ)_+ for τ<0. Both converge uniformly; their τ integrals over fixed strip approach f(w)², since for f>0 only τ∈[-f,0] contributes ∫2(τ+f)dτ=f², and analogously f<0. Thus the exact correction to M baseline is (2c_d/r)∫ f² dσ+o(r^-1). We have accounted for all near-switching directions and all pole contributions.

For the centered cylinder h_{C_r}=a+√(r²−1)|s|. Its expansion has the same horizontal and r terms, and height correction −2c_d/[r(d−1)] plus O(r^-3). Subtracting yields
\[
 M(K_r)-M(C_r)=
 \frac{2c_d}{r(d-1)}\int_{S^p}
       \big((d-2)f²-|\nabla f|²\big)\,dσ+o(r^{-1}).
\]
The coefficient is strictly negative by ℓ≥3 spherical harmonics. Thus mean-width comparison for every fixed d≥3 and all sufficiently large r. This expansion concerns actual K_r, not merely L_r (vertical extrusion comparison for mean width alone would lose the leading effect).

## 5. Dimension two and exact scope 
For d=2 the conjectured cylinder is rectangle C_r=[−1,1]×[−√(r²−1),√(r²−1)]. For r≥2 let α=arccos(1/r)∈[π/3,π/2). Three points on circle radius r with consecutive circular gaps 2α,2α,2π−4α form a triangle containing unit disk since all gaps≤2α; two side lines tangent. It has area 4√(r²−1)(1−1/r²)<4√(r²−1) and perimeter 4√(r²−1)(1+1/r)<4√(r²−1)+4. Mean width is perimeter/π, so all three are beaten. This elementary planar construction is in the classical Hajós spirit and likely immediate from known planar minimization; do not count as new planar solution. Main result is full large-r failure in every higher dimension with single centrally symmetric lift.

No need to establish existence of minima to refute the claim: admissible K_r strictly beats ANY admissible right cylinder with unit base for each functional. If minima exist (as source states by compactness), none can be such cylinder. This does not identify minimizers or claim all other cylinders (non-unit-base, non-right, general translative) excluded; original specifically right with unit bases. No uniform threshold in dimension or explicit optimal gap asked.

## AI use and review status
Independent OpenAI Dot geometry research devised complementary support lift, exact unit-ball certificate, vertical-segment extrusion comparison, signed support maximization near equator, shape/surface asymptotics. Original primary exact statement checked, classical Urysohn/AF and Hajós predecessors credited, small harmonic calculation supplied independently. Independent root review PASS on exact original source, admissibility, volume, surface-area and width asymptotics. No external/formal verification claim.

