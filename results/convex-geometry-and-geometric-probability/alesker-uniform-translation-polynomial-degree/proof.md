# Alesker 1999 Question 1: every pointwise translation-polynomial continuous valuation has a uniform degree

## Original question

> Is it true that the degrees of these polynomials are uniformly bounded for all K? (1999, §7, Question 1, p.1003.)

Exact original source: S. Alesker, "Continuous rotation invariant valuations on convex sets," Ann. of Math. 149 (1999), 977–1005, §7 Question 1 p. 1003. https://arxiv.org/abs/math/9905204 and primary journal scan https://www2.math.ethz.ch/EMIS/journals/Annals/149_3/alesker.pdf#page=27 ; direct full-text transcription lines 1792–1797 https://studylib.net/doc/10640526/continuous-rotation-invariant-valuations-on-convex-sets . Let \(\varphi:\mathcal K^d\to\mathbb R\) be Hausdorff-continuous and a valuation, with each \(x\mapsto\varphi(K+x)\) a polynomial. Alesker asks whether their degrees are uniformly bounded in K; notes d=1 affirmative by Baire. We prove affirmative for every d, by a local determination principle for arbitrary continuous valuations, with no translation-invariance or smooth-valuation theory needed.

Priority screen: actual GitHub main README blob 1e3525895e1fdf10ad0112858227b96182ffde39, length 714912 chars, no Alesker Q1 exact match. Fresh official whole LTS export 89125 rows no exact Alesker author, title, source-arXiv or pointwise/uniform translation-degree match. Exact primary, broad literature queries through 2026 (including recent Hofstätter–Knoerr 2026 "Localization of valuations and Alesker's irreducibility theorem," DOI 10.1515/crelle-2026-0104, arXiv:2510.25698, which explicitly assumes a uniform translation degree in its definition and proves a different support-localization theorem) yielded no exact prior Q1 proof. Alesker 2007 erratum (Ann Math166 p947–948) concerns quasi-smoothness and a separate monotonicity remark, not Q1. Do not claim solution of Q2 general polynomial valuation density. No absolute firstness claim. The proof does not assume that affine-smooth valuations are quasi-smooth.

## The local determination principle

Let \(\psi\) be a Hausdorff-continuous real or complex valuation on all nonempty compact convex subsets of \(\mathbb R^d\). If it vanishes on all translates of every member of one nonempty Hausdorff-open set U, then it is identically zero.

We prove the principle for d≥2. Support functions are on the unit sphere; write \(Q(h)=\nabla^2_S h+h I\). A smooth support function with Q positive definite corresponds to a smooth strictly convex body of positive curvature. Its exposed point of normal u is \(h(u)u+\nabla_S h(u)\). Such bodies are dense in the Hausdorff metric by smoothing the support function with an approximate identity on rotations and adding a small constant (ball). The space of these smooth supports, with Q>0, is convex under ordinary interpolation.

### Lemma A: local valuation differences depend only on a common support patch.

Suppose two smooth strongly convex support functions h_K,h_L coincide on a relatively open spherical patch W, and a smooth function δ≥0 is supported in a compact subset of W, with sufficiently small C² norm. Set M=K∩L. For u∈W both h and their spherical gradients agree, so the unique support points coincide. These belong to M, which is therefore nonempty, and \(h_M=h_K=h_L\) throughout W.

The function \(h_M+\delta\) is a support function. To justify this even though M need not have smooth boundary outside W, consider the positively homogeneous extension to \(\mathbb R^d\). Away from the origin it is locally convex: on cones over W, Q(h_M+δ) is positive definite because the common support is smooth strongly convex and δ small; outside the support of δ, the function is locally the convex support function h_M. Its homogeneous extension is continuous also at 0. Every line segment avoiding 0 has convex restriction by local convexity, and those through 0 are limits of parallel translated segments avoiding 0 (d≥2). Thus the extension is globally convex and positively homogeneous, hence is the support function of a nonempty compact convex body, denoted Mδ. The same argument (or Q>0) gives Kδ,Lδ.

We use the elementary fact that if \(\min(h_A,h_B)\) is a support function, then \(A\cup B\) is convex and this minimum is the support function of \(A\cap B\). The intersection statement follows at once from the support halfspace descriptions. For convexity, if \(z\in\operatorname{conv}(A\cup B)\setminus (A\cup B)\), strict separation gives vectors v,w with \(h_A(v)<z\cdot v\), \(h_B(w)<z\cdot w\). On the segment from v to w, the maximum of \(h_A-z\cdot(\cdot)\) and \(h_B-z\cdot(\cdot)\) is nonnegative, because z is in the convex hull. But their minimum, by convexity of the assumed minimum support function, is strictly negative along the entire segment, including both endpoints. At the endpoints the negative member switches from A to B; by continuity on a connected interval this is impossible (the two disjoint open negativity sets would cover the interval). Thus no such z exists. The union's support is the maximum.

In our situation, \(\min(h_K,h_{Mδ})=h_M\), and \(\max(h_K,h_{Mδ})=h_K+\delta\): outside the support of δ use \(h_M\le h_K\); on it the common supports coincide and δ≥0. The valuation property therefore implies
\[
\psi(K_\delta)-\psi(K)=\psi(M_\delta)-\psi(M).
\]
Repeating with L gives \(\psi(K_\delta)-\psi(K)=\psi(L_\delta)-\psi(L)\).

For signed δ of sufficiently small C² norm supported compactly in W the same conclusion holds. Choose a fixed nonnegative smooth cutoff σ supported in W and equal to one on the support of δ; let β=||δ||∞ σ. Both δ+β and β are nonnegative, compactly supported in W, and small in C². Apply the result first from h to h+δ+β with increment δ+β, then from h+δ to h+δ+β with increment β, and subtract. All intermediate K,L supports are strongly convex for sufficiently small δ, and both pairs share the patch. This proves Lemma A for arbitrary small signed variations with a fixed compact support inside W.

### Lemma B: implant any smooth positive-curvature support patch into a chosen Hausdorff neighborhood after translation.

Choose a smooth support h0 with Q>0 and K0∈U (density). Let h be any smooth support with Q>0, and let u0∈S^{d−1}. There exists a translation linear term a·u such that \(f=h+a\cdot u-h_0\) has value and spherical gradient zero at u0: choose \(a=(h_0-h)(u_0)u_0+\nabla(h_0-h)(u_0)\). For r=dist_S(u,u0) in a sufficiently small fixed coordinate ball, Taylor gives \(|f|\le C r^2\), \(|\nabla f|\le Cr\). Fix a small outer radius R<π/4, and choose a smooth scalar cutoff η equal to 0 for s≤0 and 1 for s≥1, with 0≤η≤1. Set
\[
\chi(u)=\eta\!\left(\frac{\log(R/r)}{T}\right)
\]
for r>0 and set χ=1 at r=0, χ=0 outside r≤R. It is smooth, equal to one on r≤Re^{-T}, and zero for r≥R. On its transition annulus,
\[
r|\nabla\chi|+r^2|\nabla^2\chi|\le C_\eta/T
\qquad (T\ge1)
\]
by differentiation, using \(|\nabla^2r|\le1/r\) for 0<r<π/4 (on the circle the bound is trivial). At all other radii the derivatives vanish. Thus
\[
Q(h_0+\chi f)
=(1-\chi)Q(h_0)+\chi Q(h)
+ f\nabla^2\chi+\nabla f\otimes\nabla\chi+\nabla\chi\otimes\nabla f .
\]
Here Q of the translation linear term is zero. Both Q(h0) and Q(h) have uniform positive lower eigenvalue on the compact sphere. Make T so large that the last three terms together have operator norm smaller than half their minimum lower bound, using the Taylor estimates and derivative bounds independent of R. Then \(H=h_0+\chi f\) is a smooth strongly convex support function. Also \(\|H-h_0\|_\infty\le C R^2\), so choose R sufficiently small that its body K_H belongs to U. On the nonempty patch \(W=\{r<Re^{-T}\}\), H=h+a·u. Translating K_H back by −a gives a strongly convex body L in the translate U−a whose support equals h on W. This proves Lemma B.

### Completion of local determination

Fix arbitrary smooth strongly convex h. Apply Lemma B at every normal, then choose finitely many of the open patches W_i whose smaller concentric subpatches still cover the sphere. Let L_i be the resulting representatives, each in a translate U−a_i and matching h on W_i. Take smooth partition of unity ρ_i with support compactly contained in W_i; choose smooth cutoffs κ_i supported in W_i, equal to one on an open neighborhood of supp ρ_i. (The smaller subpatches ensure compact support margins.)

For any smooth f of sufficiently small C² norm, define
\[
h^{(i)}=h+\sum_{j\le i}\rho_j f,\qquad
\ell^{(i)}=h_{L_i}+\kappa_i\sum_{j<i}\rho_j f,\qquad
\delta_i=\rho_i f .
\]
All h^{(i)}, \(\ell^{(i)}\), \(\ell^{(i)}+\delta_i\) have Q>0 for f small, since this is a finite collection of fixed smooth coefficients applied to f and each baseline Q>0 uniformly. The last two supports represent bodies in the same translate U−a_i because U is open in the support sup norm and the perturbations are uniformly small. On the open neighborhood of supp ρ_i where κ_i=1 inside W_i, \(h^{(i-1)}=\ell^{(i)}\). Lemma A with the signed increment δ_i therefore gives
\[
\psi(K_{h^{(i)}})-\psi(K_{h^{(i-1)}})
=\psi(K_{\ell^{(i)}+\delta_i})-\psi(K_{\ell^{(i)}})=0.
\]
We may choose a common smallness threshold for all comparisons (including the fixed bump β in the signed version), since there are finitely many and their common support curvature stays uniformly positive for small f. Summing over i proves \(\psi(K_{h+f})=\psi(K_h)\).

Thus ψ is locally constant on the C² topology restricted to smooth strongly convex support functions. Any two such functions are joined by their convex interpolation, remaining in the same class; local constancy on the connected interval means the two values agree. Since h0 has value zero, ψ is zero on this dense family, and continuity gives zero on all compact convex sets.

For d=1 one can either use Alesker's noted elementary Baire argument or prove the local principle directly. U contains an interval of positive length ℓ and all intervals with its given midpoint and lengths in a nonempty open neighborhood of ℓ. Thus ψ vanishes on all translated intervals of those lengths. For small s>0, split any interval of length ℓ+s into intervals of lengths s and ℓ, in either order. The valuation identity and zero values of the large intervals give \(\psi([x,x+s])=\psi(\{x+s\})=\psi(\{x\})\). Hence values on points are constant (join any two points by finitely many sufficiently short steps), and all small intervals have that constant value. A finite partition then gives the same value to every interval, which must be zero by the vanishing assumption. The d=0 case is immediate.

## Application: affirmative answer to Alesker Q1.

The space \(\mathcal K^d\) of nonempty compact convex sets is complete for the Hausdorff metric (equivalently, isometrically a closed subset of C(S^{d−1}) with support sup norm). By hypothesis, the closed sets
\[
F_N=\{K:\deg[x\mapsto\varphi(K+x)]\le N\},\quad N=0,1,\dots,
\]
cover \(\mathcal K^d\), where the zero polynomial is allowed. To see closedness, characterize degree ≤N, for polynomial functions, by vanishing of every (N+1)-fold translation finite difference, at every base x and for every step tuple. Each difference is a finite sum of values at translates and hence continuous in K. Conversely a polynomial of degree>N has a direction where its leading homogeneous term is nonzero and the repeated directional difference of order N+1 is not identically zero. Thus F_N is closed; it is also translation invariant.

Baire gives one N and a nonempty Hausdorff-open U⊂F_N. For arbitrary fixed steps \(y_1,\dots,y_{N+1}\) define the continuous valuation
\[
\psi(K)=\Delta_{y_1}\cdots\Delta_{y_{N+1}}\varphi(K),\qquad
\Delta_y\varphi(K)=\varphi(K+y)-\varphi(K).
\]
It vanishes on every translate of every K∈U by the defining polynomial degree bound. The local determination principle shows that ψ vanishes identically for every step tuple. Applying this also to any translate K+x yields all finite differences at all base x zero, hence each polynomial \(x\mapsto\varphi(K+x)\) has degree at most N. This is the claimed uniform bound. No assumption of SO(d) invariance, no shape smoothness for final conclusion. QED.

## Additional observation (optional, not needed)
The local principle applies to any continuous valuation regardless of pointwise polynomiality: values on all translates of any single full Hausdorff-open family determine it uniquely. It uses only support-function lattice identities, strongly convex support patch gluing with a slow logarithmic cutoff, and elementary additivity. Do not confuse this with smooth-valuation normal-cycle representation or known translation-invariant valuations' Minkowski polynomial structure.

AI Usage: OpenAI Dot developed the proof, checked the literature, and prepared the note. AI Reviewers: Independent coordinating OpenAI Dot mathematical and original-source review passed on 25 December 2026.
## Related Work

Alesker’s later valuations-on-manifolds framework and Hofstätter–Knoerr (2026) localization theorem address distinct settings and assume or develop uniform polynomiality. The original one-dimensional answer is credited. No exact later answer was identified; see note.tex for references.
