# A symmetric nonatomic counterexample to the Nevai condition everywhere on its support
Freeze 2026-12-26; complete mathematics, priority screened, independent root mathematical PASS. Distinct from Nevai 2013 Freud recurrence and Chihara quarter-class notes.

## Two precise historical questions, not equated
(1) Jonathan Breuer, Yoram Last, Barry Simon, "The Nevai Condition", arXiv:0809.2255v1, September 12, 2008, published Constr. Approx. 32 (2010), Conjecture 1.4, PDF p5, https://arxiv.org/pdf/0809.2255: for every compactly supported measure \(\rho\), the Nevai condition holds for \(\rho\)-almost every \(x\) in its support. In the authors' Eqs. (1.8)–(1.9) the Nevai condition at x is weak convergence of the probability measures
\[
 d\eta_{n,x}(y)=\frac{|K_n(x,y)|^2}{K_n(x,x)}\,d\rho(y),\qquad
 K_n(x,y)=\sum_{j=0}^n p_j(x)p_j(y),
 \qquad \eta_{n,x}\Rightarrow\delta_x .
\]
Here \(p_j\) are the real orthonormal polynomials with positive leading coefficients. Source compact infinite support; no assumption inf recurrence coefficient >0 in Conjecture 1.4.

(2) Walter Van Assche's report "Orthogonal Polynomials and Approximation Theory: some open problems", 2008 workshop, Problem 1.6 (p7, Eq. (1.5)), https://wis.kuleuven.be/analyse/members/walter/jatopen-problems.pdf#page=7: the literal formulation seeks almost-everywhere convergence
\[
 R_n(x):=\frac{|p_n(x)|^2}{K_n(x,x)}\longrightarrow0
\]
for every compactly supported orthogonality measure. Van Assche identifies this with BLS, but original BLS Conjecture 1.4 concerns kernel localization. Their Theorem 1.2 asserts equivalence under \(\inf_n a_n>0\). We do not assume or use that equivalence. We disprove **both precise statements directly**, with the same measure.

## Theorem
There exists a symmetric, nonatomic probability measure \(\mu\) with compact support \(E\subset[-1,-1/2]\cup[1/2,1]\), in fact \(E\) of logarithmic capacity zero (and Hausdorff dimension zero), such that for every \(x\in E\):
\[
 \limsup_{n\to\infty}\eta_{n,x}(I_{\mathrm{opp}(x)})\ge\frac16,
 \qquad
 \limsup_{n\to\infty}\frac{p_n(x)^2}{K_n(x,x)}\ge\frac14,
 \tag{T}
\]
where \(I_+=[1/2,1],\ I_-=[-1,-1/2]\), and \(I_{\mathrm{opp}(x)}\) is the interval opposite the sign of \(x\). In fact each bound arises as an actual subsequential limit along corresponding stages of the construction (possibly different polynomial indices for the two quantities). Because the distance between I+ and I− is one, the first inequality excludes \(\eta_{n,x}\Rightarrow\delta_x\) at every support point. The second excludes the ratio limit separately, without any recurrence coefficient restrictions. Symmetry gives Jacobi diagonal \(b_n=0\) if desired, but no claim of a positive lower bound on \(a_n\).

## 1. Finite atomic Christoffel matrices
Let \(\nu=\sum_{i=1}^{N} w_i\delta_{z_i}\) be a probability measure on N distinct real nodes, positive weights. For \(0\le j\le N-1\), let \(p_j^\nu\) be its orthonormal polynomials. Set \(U_{ij}=\sqrt{w_i}p_j^\nu(z_i)\), with polynomial index j from 0 to N−1. Orthogonality makes U an N×N orthogonal matrix. If \(v_i=\sqrt{w_i}p_{N-1}^\nu(z_i)\) is its last column, then the weighted kernel matrices satisfy
\[
 \sqrt{w_iw_j}K_{N-1}^\nu(z_i,z_j)=\delta_{ij},\quad
 \sqrt{w_iw_j}K_{N-2}^\nu(z_i,z_j)=\delta_{ij}-v_iv_j .
 \tag{1}
\]
Consequently the highest-degree ratio is exactly \(R_{N-1}^\nu(z_i)=v_i^2\). For any set of nodes \(A\) not containing \(z_i\), the normalized degree N−2 Christoffel mass is
\[
 \eta_{N-2,z_i}^\nu(A)=
 \frac{v_i^2\sum_{j:z_j\in A}v_j^2}{1-v_i^2}.
 \tag{2}
\]
Denominator positive because \(K_{N-2}^\nu(z_i,z_i)>0\) (constant polynomial is included for N≥2).

We also have an exact inverse Vandermonde formula. Define \(D_i=\prod_{j\ne i}(z_i-z_j)\ne0\). Lagrange interpolation says \(\sum_i z_i^k/D_i=0\) for \(0\le k<N-1\), by equating leading degree N−1 coefficients of the interpolation identity for \(x^k\). Hence the vector \(r_i=(\sqrt{w_i}D_i)^{-1}\) is nonzero and orthogonal to the N−1 weighted evaluation columns of all polynomials of degree at most N−2. Their orthogonal complement is one-dimensional, so
\[
 v_i^2=\frac{1/(w_i D_i^2)}{\sum_j1/(w_j D_j^2)} .
 \tag{3}
\]
This identity is standard finite interpolation/orthogonal projection, and we give it for self-containment.

## 2. Symmetric paired splitting makes a distant kernel component
Suppose \(\sigma\) is a symmetric finitely supported probability measure on N_0≥2 nodes, with positive nodes strictly inside \(I_+\), negative nodes their reflections. Choose a positive node \(a\in(1/2,1)\) of weight w, with its mirror \(-a\) also of weight w. For \(\delta>0\) sufficiently small, replace \(a\) by \(a-\delta,a+\delta\) each of weight \(w/2\), and \(-a\) by the reflected pair \(-a+\delta,-a-\delta\) each of weight \(w/2\). Leave every other node unchanged. Let \(\nu_\delta\) denote the symmetric N=N_0+2 point measure.

In this new node set, for each of the two children \(z=a\pm\delta\), one factor of its Vandermonde derivative \(D_z=\prod_{y\ne z}(z-y)\) is \(\pm2\delta\). Every other factor converges to a nonzero constant as \(\delta\downarrow0\), including the **two** factors from the distant reflected children (both converge to \(2a\)). Thus \(|D_z|/(2\delta)\to d>0\) with the same d for both positive children. Symmetry of the whole new set gives exactly \(|D_{-z}|=|D_z|\), and equal weights for all four children. For every other node y, all factors converge to nonzero constants, because no other node equals either a or −a. Formula (3) therefore implies
\[
 v_z^2\longrightarrow1/4\quad\text{for each of the four children},\qquad
 v_y^2\longrightarrow0\quad\text{for each unchanged node}.
 \tag{4}
\]
Indeed the four divergent summands have equal leading coefficient \((w/2)^{-1}(2\delta d)^{-2}\) and all others are bounded. Because the node set and weights are symmetric, (3) gives \(v_{-z}^2=v_z^2\) exactly and hence \(\sum_{z\in I_+}v_z^2=\sum_{z\in I_-}v_z^2=1/2\). For each selected child z, (1)–(2) now imply, as \(\delta\downarrow0\),
\[
 R_{N-1}^{\nu_\delta}(z)\longrightarrow \frac14,\qquad
 \eta_{N-2,z}^{\nu_\delta}(I_{\mathrm{opp}(z)})
 =\frac{v_z^2}{2(1-v_z^2)} \longrightarrow\frac16 .
 \tag{5}
\]
Thus simultaneous paired splitting is essential to the nonlocality conclusion: just splitting one atom gives ratio spikes but not distant kernel mass. Here both are produced by an elementary rank-one complement.

## 3. Continuity under localized future refinement
Equip probability measures on the fixed compact \(J=I_+\cup I_-\) with the weak topology, metrized by 1-Wasserstein \(W_1\) (or bounded-Lipschitz distance). For a fixed finite degree n and measure \(\nu\) having at least n+1 distinct support points, its moment Gram matrix
\[
 M_n(\nu)=\int m_n(y)m_n(y)^\top\,d\nu(y),\quad m_n(y)=(1,y,\dots,y^n)^\top
\]
is positive definite: a nonzero polynomial of degree at most n cannot vanish at all n+1 support points. It depends continuously on \(\nu\) in this topology. In a sufficiently small neighborhood it remains positive definite. The reproducing kernel is
\[
 K_n^\nu(x,y)=m_n(x)^\top M_n(\nu)^{-1} m_n(y).
\]
Consequently \(K_n^\nu(x,x)>0\) and depends continuously on \((\nu,x)\). (Alternatively p_0=1 for probability measures.) Orthonormal polynomial coefficients of each degree at most n depend continuously on the moment entries, via finite Gram–Schmidt with positive normalizing norms. Therefore \(R_n^\nu(x)\) is jointly continuous for such measures and x. 

For a fixed choice of left or right interval A, the indicator \(\mathbf 1_A\) is continuous on J, since I+ and I− are disjoint closed intervals with positive separation. Thus
\[
 \eta_{n,x}^\nu(A)
 =\frac{\int \mathbf 1_A(y) K_n^\nu(x,y)^2\,d\nu(y)}
 {K_n^\nu(x,x)}
\]
depends continuously on (\(\nu,x\)) when \(\nu\) is supported on J. This follows directly by expanding the polynomial kernel in y: its coefficients and finitely many integrals of \(y^k\mathbf 1_A(y)\) vary continuously. No reliance on positive density or a_n≥a>0.

In particular, at any fixed finite stage measure \(\nu=\sum_i w_i\delta_{z_i}\) and inequality (5) approximately satisfied at selected children, there are a radius \(\tau>0\) in W_1 and small neighborhoods of those child nodes such that the two finite-degree quantities vary by less than any specified positive tolerance, simultaneously at all selected children. To ensure that *all future refinements* lie in that weak neighborhood, choose pairwise disjoint closed intervals \(J_i\subset J\) centered at the z_i, each radius less than \(\tau\). Any probability measure supported on their union assigning \(J_i\) mass \(w_i\) has \(W_1(\mu',\nu)\le\max_i\operatorname{rad}(J_i)<\tau\): transport each interval mass to its center. For symmetric nodes/radii, mirror intervals and mass constraints are identical. We can make all radii arbitrarily small and fit them inside the previous parent intervals. This preserves (5) for every future refinement, with evaluation point any x in a chosen child's interval, not merely its stage center.

## 4. Infinite nested measure, with paired breadth-first splitting
Start from \(\nu_0=\tfrac12\delta_{3/4}+\tfrac12\delta_{-3/4}\). Assign disjoint symmetric closed intervals about those nodes, strictly contained in I±. Think of one binary tree on each side, with matching nodes reflected. Enumerate the finite binary words in breadth-first order, breaking ties lexicographically. At stage k≥1, split the two current leaf atoms corresponding to the kth word, one on the positive side and its mirror. (Every parent word precedes its children, so that word is always a leaf when processed.) Each split increases total node count by two. With \(N_k=2+2k\), define degrees \(r_k=N_k-1\) and \(n_k=N_k-2\). Let \(\epsilon_k=2^{-k-6}\). Make the simultaneous split \(\delta_k>0\) small enough to lie inside the respective old intervals, distinct from other nodes, and by (5) ensure at all four selected children z:
\[
 |R_{r_k}^{\nu_k}(z)-1/4|<\epsilon_k,\qquad
 |\eta_{n_k,z}^{\nu_k}(I_{\mathrm{opp}(z)})-1/6|<\epsilon_k .
 \tag{6}
\]
The two degrees are valid since \(\nu_k\) has \(N_k\) distinct atoms.

After choosing \(\nu_k\), replace each current interval by a smaller closed interval centered at its new/retained atom, using the continuity neighborhoods of Step 3 so that for **any** later measure with the same total masses per current interval, both quantities in (6) at every x in each selected child's interval differ from their corresponding values at its center by less than \(\epsilon_k\). Shrink *all* current intervals (not only the four new ones) enough to get the requisite W_1 proximity. Keep them pairwise disjoint, symmetric, contained in the interiors of the previous corresponding intervals (new children inside the parent's interior), with radii strictly positive and diameters at most \(\exp(-4^k)\). Every unsplit atom remains at its old center so shrinking is always possible. All subsequent refinements preserve the mass of each current interval by nested containment and exact equal splitting.

Let \(E_k\) be the union of the \(N_k\) current closed intervals. They are nested nonempty compact sets, and diameters of individual components tend to zero. There is a well-defined limiting measure \(\mu\): choose left/right sign uniformly, then an independent fair infinite binary path; its successive nested leaf intervals (including intermediate shrinkings until that path's next split) have a unique common point. This random point defines \(\mu\) and assigns each stage leaf interval exactly its designated weight \(2^{-\mathrm{depth}-1}\). The map from paths to points is measurable (even continuous by shrinking diameters at each completed depth). Its image is \(E=\bigcap_k E_k\), because a point in the intersection has a unique consistent path in one side; all paths eventually split at each depth. Every leaf contains descendants of positive measure, so support of \(\mu\) is all E (given any neighborhood of a point x, a sufficiently small leaf interval lies inside it). \(\mu\) is symmetric by sign reflection and nonatomic because any point has a unique path and its nested interval weights go to zero. It has infinitely many support points and all orthonormal polynomials exist.

For every x∈E, there are infinitely many stages k at which its ancestor is one of the pairs split at that stage (one per depth). At each such stage, x lies in the interval of a selected child z, and \(\mu\) is one of the admissible future measures in Step 3. Thus
\[
 |R_{r_k}^{\mu}(x)-1/4|<2\epsilon_k,\qquad
 |\eta_{n_k,x}^{\mu}(I_{\mathrm{opp}(x)})-1/6|<2\epsilon_k .
\]
As k→∞ along this point-dependent sequence, r_k,n_k→∞ and \(\epsilon_k\to0\). Both asserted subsequential limits follow. For the actual Nevai condition, test against any fixed continuous function on \(\mathbb R\) equal to one on the opposite interval and zero on the own interval; its value at x is zero and its integral along the subsequence tends to 1/6. Thus weak convergence to \(\delta_x\) fails. This directly refutes BLS 1.4, as well as the separate ratio claim of Van Assche Problem1.6.

### Polar support, optional scope
The cover of E by \(N_k=2+2k\) intervals of diameter at most \(\exp(-4^k)\) gives zero Hausdorff dimension. For any probability measure \(\lambda\) supported on E, the logarithmic energy with kernel \(\log(2/|x-y|)\ge0\) on [-1,1] satisfies
\[
 \int\!\!\int \log\frac{2}{|x-y|}\,d\lambda(x)d\lambda(y)
 \ \ge\ 4^k\sum_{i=1}^{N_k}\lambda(J_i)^2
 \ \ge\ 4^k/N_k\to\infty .
\]
The diagonal has infinite kernel as usual; if energy already infinite, inequality remains valid. This proves E has logarithmic capacity zero by its variational definition (constant log2 does not affect finiteness). In particular \(\mu\) is singular continuous; no claim to disprove absolutely continuous or nonpolar-measure pointwise forms. This polar construction is consistent with modern localization theorems under nonpluripolar hypotheses.

## Priority/related work
- Breuer–Last–Simon, "The Nevai Condition", arXiv:0809.2255v1 (2008), Constr. Approx. 32 (2010); primary Conj1.4 and theorem1.2 verified. Their examples of regular measures with failures on a Lebesgue-large subset do not claim failure on a positive-ρ-measure subset. The introduction and final §9 explicitly leave Conj1.4. Our construction uses neither their coefficient condition nor their sparse Jacobi approach.
- Walter Van Assche, 2008 workshop report Problem1.6, exact PDF Eq1.5 confirmed. We independently disprove the literal ratio formulation, not by using BLS equivalence.
- D. S. Lubinsky, "On Christoffel Functions and Related Quantities for Compactly Supported Measures" (2010), author PDF https://lubinsky.math.gatech.edu/Research%20papers/TexasProceedings2010Vn2.pdf#page=7 repeats BLS as Conj1.7 and proves convergence in measure on a.c. part; no overlap with singular continuous counterexample.
- Siarhei Finski, *On the Localization of the Bergman Kernel and applications to Toeplitz theory*, arXiv:2508.03416v2 (2026), Section 4.2, equation (4.25), asks the narrower Nevai question for measures not giving full mass to pluripolar subsets. Our measure is fully polar, so this newer question and the positive integrated theorem under nonpolar hypotheses remain untouched.
- R. Szwarc, "A counterexample to subexponential growth of orthogonal polynomials", Constr. Approx. 11 (1995), 381–389, author PDF https://www.math.uni.wroc.pl/~szwarc/ps/contr.pdf; pointwise exponential growth at a support point, not μ-a.e. kernel failure. Other BLS examples similarly pointwise/Lebesgue failure rather than actual measure a.e.
- Current MNS cached main README no BLS/Nevai condition/Christoffel-Darboux kernel match. Direct aiXiv corpus (20,392 papers, 15,049 problems) full-text queries "Breuer Last Simon Nevai condition", "0809.2255", "Christoffel Darboux kernel localization" returned zero; "Nevai condition" returned one unrelated Wermer invariant-subspaces paper. Frontier exact source searches gave only Breuer–Major theorem and unrelated measure/recurrence/orthogonality results. Zenodo exact phrase "Nevai condition" and "Christoffel-Darboux" AND "Nevai" both zero. Targeted general primary searches no exact nonatomic paired-splitting counterexample. Full LTS/FC and ProbXiv direct screen is recorded below. Do not claim universal literature absence.
- Fixed finite-dimensional Lagrange interpolation, moment Gram continuity, and nested measure construction are standard tools fully proved. New mechanism is the symmetric paired split concentrating one discarded polynomial direction across separated intervals, leaving normalized kernel mass 1/6 opposite and permitting repeated mass-preserving refinements. No numerical experiment, no machine formalization or human verification claim.

## Final priority and independent review, 09:08 UTC
- Root reviewed both original formulations and all mathematical steps (finite projection and barycentric vector, paired split, weak moment continuity, nested atomic mass construction, zero-capacity energy). Full mathematical PASS. No human or machine formalization claim.
- Final BLS bibliographic details: Constructive Approximation 32(2) (2010), 221–254, DOI 10.1007/s00365-009-9055-1. Van Assche chapter, Contemporary Mathematics 507 (2010), 287–298, in Recent Trends in Orthogonal Polynomials and Approximation Theory (author bibliography confirmed at https://wis.kuleuven.be/analyse/members/walter/). Original question dates to 12 September 2008.
- Important correction to preliminary Finski entry: Siarhei Finski, *On the Localization of the Bergman Kernel and applications to Toeplitz theory*, arXiv:2508.03416v2, 24 March 2026, Math. Ann. 394 (2026), article 102, DOI 10.1007/s00208-026-03436-2. Section 4.2, PDF p34, equation (4.25) asks the a.e. Nevai condition for an arbitrary measure which does not give full mass to pluripolar subsets. The present measure gives FULL mass to a polar set, so neither the newer **narrower** question nor the positive integrated theorem is contradicted.
- Full current Left to Solve API: 91,205 records, no exact BLS/Van Assche match. Formal Conjectures main tree SHA 685248…3277 no exact file match. MathNotSlop current main README SHA b126fcafb2c2b3186f23f611ca6891a1169d476f: no Breuer, Nevai condition, Christoffel–Darboux, Van Assche match. ProbXiv direct API queries Nevai (5; unrelated Nevai-class convergence and norm asymptotics), Breuer (4; unrelated group/other spectral tangent measure), Van Assche (0), Christoffel (21; only Ignjatović’s distinct unbounded-coefficient asymptotic conjecture potentially adjacent; its detail page has no comments). Website and direct API both yield no BLS/Van Assche exact entry. aiXiv and Zenodo negative as above. Limited public priority screen, not proof of absence. No prize claim.
