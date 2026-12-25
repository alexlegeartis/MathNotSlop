# Sadi (1992), locality of B-regularity: a connected sector-annulus counterexample
Status: complete mathematical refutation independently verified against original primary source by separate OpenAI Dot parent reviewer; ★4 one original, survey repeat not counted. Related 2010 primary chapter remains unavailable, but indexed official review describes different regularity issue. No absolute priority claim.
Canonical question key: sadi-1992-section6-p116-b-regular-local-regularity-converse
Attempt ID: topology-20261225-sadi-sector-annulus-boundary-harnack-01

## Exact original
Amar Sadi, Some types of regularity for the Dirichlet problem, Nagoya Mathematical Journal 126 (June 1992), pp.103–124, DOI 10.1017/S0027763000004013. Publisher full scanned PDF https://www.cambridge.org/core/services/aop-cambridge-core/content/view/620E7F72E60E8BB1A78F41A02E75F9F5/S0027763000004013a.pdf/some_types_of_regularity_for_the_dirichlet_problem.pdf#page=14, printed p116 after (6.2).
Definition 2.1: for Green open Ω and y∈∂Ω, y is B-regular if every resolutive boundary f bounded in some relative neighborhood of y has its Perron–Wiener–Brelot solution bounded in some interior neighborhood of y. Definition 6.1 for finite boundary points: lB-regular if there exists a positive null sequence r_j with y B-regular in B(y,r_j)∩Ω for every j. §6 p116 proves lB→B, then asks verbatim: “if a point is B-regular, is it lB-regular?”
Also Hayman–Lingham, Research Problems in Function Theory, 2019, Chapter 3 DOI10.1007/978-3-030-25165-9_3, Problem 3.33 attributed to Armitage–Sadi, explicitly bounded open subset of R^n, n≥2; updated “No progress on this problem has been reported to us.” Accessible author arXiv:1809.07200 https://arxiv.org/pdf/1809.07200#page=71, and Springer edition indexed preview. These are one original question.

## Theorem
There is a bounded connected plane domain Ω with 0∈∂Ω that is globally B-regular, indeed L-regular in Sadi's Definition 1.3, but 0 is not B-regular in Ω∩B(0,r) for *every* 0<r<1. Hence the original question has a negative answer even for connected planar domains. The proof uses the precise quantitative criterion of Sadi Theorems 3.1 and 3.5 (printed pp110,112), not an unjustified continuity of unbounded Dirichlet data at a regular point.

## Construction and global regularity
Choose pairwise disjoint open angle intervals I_n=(2^{-n},2^{-n}+2^{-n-2})⊂(0,1), and write a_n for the left endpoint, δ_n=2^{-n-2} for its width and θ_n=a_n+δ_n/2 for its midpoint. Put
\[
S_n={z:0<|z|<2,\ \arg z\in I_n\},\qquad
\Omega=\{z:1<|z|<2\}\cup\bigcup_{n\ge1} S_n.
\]
The sectors overlap the annulus, so Ω is a bounded connected open Green domain. A fixed exterior angle at 0 lies entirely in its complement.

Fix anchor A=3/2 (real). Let f≥0 be a resolutive function on ∂Ω which vanishes for |z|<R_0, and let U=H_{f,Ω}. For a fixed 0<R<min(1,R_0), and each n, let D_n=S_n∩B(0,R) and Γ_n={|z|=R,arg z∈I_n}. The standard harmonic-measure representation of resolutive nonnegative boundary data and the strong Markov property give
\[
U(z)=\int_{\Gamma_n} U(\zeta)\,d\omega^{D_n}_z(\zeta),\qquad z\in D_n.
\]
Indeed exit from D_n through its radial sides or vertex is exit from Ω at a point where f is 0, and exit through open circular arc Γ_n occurs at an interior Ω point. The two endpoints have zero harmonic measure: D_n is a simple sector, and the explicit conformal map below gives the same conclusion. Nonnegative integrals allow the Markov decomposition for unbounded f. One may equivalently use Sadi's own restriction identity (6.2), which identifies H_{f,D}=H_{F,D_n} with boundary values 0 on the old boundary and U on the interior boundary. The argument does not assume U is bounded near 0 in advance.

Map D_n conformally onto the upper half-unit disk by
\[
w=(e^{-ia_n}z/R)^{\pi/\delta_n}
\]
with the branch of argument between 0 and δ_n. Its circular arc maps onto {e^{iφ}:0<φ<π}. The density of harmonic measure on that semicircle relative to dφ/(2π) is
\[
K(w,\phi)=P(w,e^{i\phi})-P(\bar w,e^{i\phi})
=\frac{4(1-|w|^2)\,\Im w\,\sin\phi}
 {|e^{i\phi}-w|^2|e^{i\phi}-\bar w|^2},
\quad P(w,\xi)=\frac{1-|w|^2}{|\xi-w|^2}.
\]
This follows from the reflection formula for the disk Poisson kernel, or by extending semicircular data oddly across the real diameter and applying the full-disk Poisson formula. For |w|≤1/4, the denominators are bounded away from zero, hence 0≤K(w,φ)≤C|w|sinφ. At w=i/2, the denominators are bounded above, giving K(i/2,φ)≥c sinφ. Both constants are absolute. Consequently if |w|≤1/4,
\[
U(z)\le C_1\left(\frac{|z|}{R}\right)^{\pi/\delta_n}U(z_n),
\quad z_n=R 2^{-\delta_n/\pi}e^{i\theta_n},
\]
where z_n maps to i/2. This comparison holds by positive integration; no boundedness of arc values is needed.

Now compare U(z_n) to U(A) using Harnack chains. Along the fixed radius 3/2 circle in the annulus, compactness gives U((3/2)e^{iθ})≤C_0 U(A) uniformly in θ. In logarithmic coordinates the sector is a strip of width δ_n and radial variable x=log|z|. Its centerline segment from log(3/2) to logR−(δ_n/π)log2 lies inside the strip x<log2. Each disk of radius δ_n/4 centered on this segment is contained in the strip because δ_n≤1/8 and log(2/(3/2))>1/8. Positive harmonic U∘exp is harmonic there. Cover the segment by successive points at distance at most δ_n/8, at most
\[
 8\log(3/(2R))/\delta_n+8\log 2/\pi+1
\]
steps; the Harnack ratio in each ball is at most 3. Therefore
\[
U(z_n)\le C_2\exp\{8\log3\cdot\log(3/(2R))/\delta_n\}\,U(A).
\]
Combining estimates, whenever |z|/R≤e^{-1} (which ensures |w|≤1/4 uniformly),
\[
U(z)\le C_3\exp\left\{\frac{-\pi\log(R/|z|)+8\log3\log(3/(2R))}{\delta_n}\right\}U(A).
\]
For fixed R, the exponent numerator tends to −∞ as |z|→0; once negative, using δ_n≤1/8 gives uniform convergence to zero of the exponential. Thus for every ε>0 there exists ρ(R,ε)>0 with
\[
U(z)\le\varepsilon U(A),\quad |z|<\rho,\ z\in\Omega
\]
for every nonnegative resolutive f vanishing on ∂Ω∩B(0,R). This is exactly condition (iii) of Sadi's Theorem 3.5, which implies L-regularity and hence B-regularity by its equivalence with (ii); Theorem 3.1 gives B-regularity directly. This quantitative uniform bound also proves that the global estimate does not depend on integrability constants for each individual f other than U(A).

## Every small truncation fails
Fix 0<r<1. Ω_r=Ω∩B(0,r) has precisely the disjoint sector components C_n=S_n∩B(0,r). On the boundary of Ω_r define nonnegative finite-valued Borel data g by g=k_n on the open circular arc |z|=r, arg z∈I_n, and g=0 elsewhere (including arc endpoints and limit-ray points). For each n choose x_n=(r/(n+1))e^{iθ_n}; the harmonic measure p_n of its own arc in C_n is positive by the disk kernel formula. Choose k_n=n/p_n. Each C_n sees bounded data (≤k_n) on its boundary, since angular intervals are separated by gaps, and hence g restricted to that component is resolutive. Global resolutivity in Ω_r follows from the local componentwise harmonic-measure representation; every interior point belongs to one component, sees only that component's boundary, and its integral is finite. Equivalently nonnegative truncations g∧m are bounded resolutive and their PWB integrals increase to the componentwise finite harmonic function, giving resolutivity by the standard monotone convergence theorem. At x_n, H_{g,Ω_r}(x_n)=n. Yet g vanishes throughout the relative boundary portion |z|<r. Since x_n→0, 0 is not B-regular in Ω_r. This holds for every r<1, so no defining null sequence exists.

## Priority audit
Author's Theorems 3.1 and 3.5 are credited for the quantitative characterization. His Example 1.8 uses disconnected rectangles for regular but not B-regular points; it is not the global-B/local-not-B counterexample here. Armitage's 1976 strong regularity and Sadi's finite union/Lipschitz/NTA sufficient conditions are prior. The present disconnected truncations and globally connected sector-annulus geometry specifically separate B and lB. The 2019 source still marks problem 3.33 unreported. Actual MathNotSlop catalogue 7554c0a2cd30b1a4fb2507de264cc2b9b7dcfca1 has no exact heading/source/semantic match; official full Left to Solve 88874 rows exact query Armitage/Sadi/lB-regular zero. 
**Closely titled related chapter (scope checked through review below):** Paul M. Gauthier, Whether regularity is local for the generalized Dirichlet problem, in Hilbert Spaces of Analytic Functions, CRM Proceedings and Lecture Notes 51 (2010), 211–214, DOI10.1090/crmp/051/16. Exact title closely relevant; full text and abstract not yet accessed. Google Books preview lists its page 211 but does not expose chapter; author webpage only course links. Need verify whether it treats ordinary PWB regularity vs strong/local B-regularity before any originality claim. If it is exact prior, retain this as an independent alternative only, no original count.

AI usage: independent OpenAI Dot mathematical research agent derived the sector-annulus proof and checked exact primary source. Separate OpenAI Dot parent review independently verified Thm3.5(iii), p116 (6.2), the reflected Poisson kernel comparison, log-strip Harnack uniform decay and componentwise finite resolutivity of unbounded truncation data. Full Gauthier text limitation remains.

## Gauthier 2010 scope check (19:30 UTC amendment)
The official zbMATH Open API record Zbl1205.31003 (document id 5794301, https://zbmath.org/5794301) includes George Stoica's exact review: “By means of a counterexample, the author proves that a regular boundary point for the classical Dirichlet problem need not be regular for the Perron solutions of the Dirichlet problem.” Thus the reviewed conclusion is classical regularity vs strong/unbounded-data regularity, rather than global B-regularity vs local B-regularity. Sadi's own Example 1.8 already discusses classical regular but not B/L. Our origin is globally L-regular, so that assertion does not itself settle the current question. Crossref and OpenAlex confirm Gauthier's chapter date and no open full text; AMS direct PDF gives 403; Google Books page 211 gives 429; author page no chapter. The precise full text remains unavailable, so cite the review and explicitly disclose the limitation, but the identified reviewed theorem gives no exact prior closure. Independent root audit completed and passed, with this limitation disclosed; no unconditional claim of priority.
