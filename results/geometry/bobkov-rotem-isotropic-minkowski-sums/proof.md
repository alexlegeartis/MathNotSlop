# Bobkov–Rotem's 2014 isotropic Minkowski-sum problem
**Status:** full proof frozen, independent root mathematical review PASS (26 Dec 2026), no publication. Proposed ★4 Proof of old explicit full question, with stronger arbitrary fixed convex summand and arbitrary positive-definite covariance shape; no firstness claim. Key bobkov-rotem-2014-problem1-isotropic-minkowski-sum, geom26-152.

## Exact source and priority
Liran Rotem, *On Isotropicity with Respect to a Measure*, in B. Klartag and E. Milman (eds.), *Geometric Aspects of Functional Analysis: Israel Seminar (GAFA) 2011–2013*, Lecture Notes in Mathematics 2116 (2014), 413–422, DOI https://doi.org/10.1007/978-3-319-09477-9_27. Author's full manuscript https://lrotem.net.technion.ac.il/files/2020/12/isotropicity.pdf#page=6 exact Problem 1 after Proposition2:
For a specified Euclidean ball B of radius r>0, the printed question asks: “Given a convex body C, is it always possible to find T ∈ SL(n) such that TC + B is isotropic?”
The author credits Prof. Bobkov for posing it. The original source p2 explicitly defines a “body” as origin-symmetric compact set with nonempty interior, and isotropic as direction-independent unnormalized second moments, *no fixed volume or covariance scalar required*. So C is an origin-symmetric convex body and B the centered Euclidean ball in this setting. The affirmative theorem below covers exact scope and much more, with centered covariance formulation removing symmetry and allowing arbitrary fixed compact convex summands. In symmetric case covariance coincides with normalized raw second moments, and scaling by volume is irrelevant. Published final chapter DOI and institutional metadata verified; exact question from author's manuscript, not final typesetting observed.
Before attack actual main README 782741 chars, complete official LTS solved export 90983 rows, author/title/subject filters no hits; second fresh exact author DOI and institutional PDF filters also zero. Targeted searches for Bobkov–Rotem Minkowski addition, exact paper and problem, and 2025/26 covariance/isotropic position Minkowski sums yielded no earlier exact source. Bobkov and Rotem's earlier critical-point approach to isotropic intersections or restriction of a measure, already proved in their papers, is distinct. Our argument uses a standard topological degree homotopy on the space of trace-zero symmetric matrices, not a new covariance or degree theorem. 

## Strong theorem
Let C be any compact convex body with nonempty interior in R^n, and let B be any nonempty compact convex set (even lower-dimensional). For any positive definite symmetric matrix D, there exists \(T\in SL(n)\) such that the covariance of the uniform law on \(TC+B\) equals a positive scalar multiple of D. In particular with D=I and centered symmetric C,B, the Minkowski sum is isotropic in Bobkov–Rotem's sense. All n≥1, all fixed B, no uniqueness or fixed overall size assertion.

We write
\[
  \Sigma(K)=\frac{1}{|K|}\int_K(x-c_K)(x-c_K)^Tdx,\qquad
  c_K=\frac{1}{|K|}\int_K x\,dx
\]
for full-dimensional compact convex K. It is symmetric positive definite, continuous under Hausdorff convergence of full-dimensional convex bodies (indicators converge a.e. away from the limit boundary, which is Lebesgue-null; on bounded common support apply dominated convergence to volume/first/second moments). It transforms as \(\Sigma(AK)=A\Sigma(K)A^T\) for nonsingular linear A, by change of variables, and is invariant under translation.

### Uniform moment-width elementary estimate
For a unit direction u and body K, let w=w(K,u)=max_{x∈K} u·x−min_{x∈K}u·x>0. If X is uniform on K then
\[
  4^{-2n-1}w^2\ \le\ \operatorname{Var}(u\cdot X)\ \le\ w^2.
\]
Upper bound is immediate from range. For lower pick x_−,x_+ attaining min/max projection. The two sets \(K_\pm=(3/4)x_\pm+(1/4)K\) lie in K by convexity, have volumes \(4^{-n}|K|\), and projections separated by at least w/2. For independent X,Y uniform on K, each of the disjoint events X∈K_+,Y∈K_− and X∈K_−,Y∈K_+ has probability \(4^{-2n}\), and \(|u\cdot(X-Y)|\ge w/2\) there. Using Var(u·X)=1/2 E[(u·(X−Y))²] gives the stated constant. No symmetry needed.

### Covariance homotopy
Pre-isotropize C: \(T_0=(\det\Sigma(C))^{1/(2n)}\Sigma(C)^{-1/2}\in SL(n)\) and let \(C_0=T_0C\). Then \(\Sigma(C_0)=cI\), c>0. For n=1 all covariances already proportional to any positive scalar, so assume n≥2.

Let \(E=\{X=X^T:\operatorname{tr}X=0\}\), finite-dimensional real vector space of dimension \(n(n+1)/2-1\). For \(s\in[0,1]\), \(X\in E\), put \(K_{s,X}=e^X C_0+sB\). Matrix exponential e^X is positive definite with determinant 1. This family consists of full-dimensional compact convex bodies and depends continuously on (s,X) in Hausdorff distance (Minkowski support addition and linear maps continuous; s=0 yields C_0 transformed). Define continuous map \(F_s:E\to E\) by
\[
 F_s(X)=\log\Sigma(K_{s,X})-
        \frac{\operatorname{tr}\log\Sigma(K_{s,X})}{n}\,I.
\]
Principal logarithm is continuous on SPD matrices. At s=0,
\[
 \Sigma(K_{0,X})=e^X cI\,e^X=ce^{2X},\qquad F_0(X)=2X.
\]

Crucially \(F_s\) is uniformly proper as \(\|X\|\to\infty\), independently of s∈[0,1]. Let \(\ell=\lambda_{\max}(X)\ge0\), \(m=\lambda_{\min}(X)\le0\), with unit eigenvectors u,v respectively. Put \(a=\min_{\theta}w(C_0,\theta)>0\) (compact full-dimensional C_0), \(b=\max_{\theta}w(C_0,\theta)<∞\), \(b_B=\max_\theta w(B,\theta)<∞\). Width is additive under Minkowski addition and transforms by support homogeneous linear pullback; hence
\[
 w(K_{s,X},u)=e^\ell w(C_0,u)+s w(B,u)\ge a e^\ell,\quad
 w(K_{s,X},v)=e^m w(C_0,v)+s w(B,v)\le b+b_B.
\]
By the preceding bound on directional variances and the Rayleigh variational bounds,
\[
 \frac{\lambda_{\max}(\Sigma(K_{s,X}))}
      {\lambda_{\min}(\Sigma(K_{s,X}))}
 \ge \frac{4^{-2n-1}a^2 e^{2\ell}}{(b+b_B)^2}.
\]
The eigenvalue spread of \(F_s(X)\) is precisely the logarithm of this condition number, and the Frobenius norm is at least the spread divided by \(\sqrt2\) (Cauchy–Schwarz on the max and min eigenvalues). For trace-zero symmetric X, \(\ell\to∞\) whenever \(\|X\|_F\to∞\): if \(\ell\le L\), then each eigenvalue lies between \(-(n-1)L\) and L. So \(\inf_{s∈[0,1]}\|F_s(X)\|_F\to∞\). This verifies properness with no differentiability of C or B.

Let \(Y=\log D-(\operatorname{tr}\log D/n)I\in E\). Choose a sufficiently large Euclidean ball in E centered at 0 so that for all X on its boundary and all s, \(\|F_s(X)\|>\|Y\|\), and Y/2 is in its interior. The continuous maps \(X\mapsto F_s(X)-Y\) have no boundary zero for the entire homotopy. Their Brouwer degrees at 0 agree. For s=0 the map is \(X\mapsto2X-Y\), which has degree +1 (one simple zero with positive determinant derivative). So s=1 degree is +1, and some \(X_*\) in the ball satisfies \(F_1(X_*)=Y\). The trace-normalized matrix log is the same iff the matrices are positive scalar multiples (subtract logs by an additive scalar I and exponentiate). Thus \(\Sigma(e^{X_*}C_0+B)=\alpha D\), α>0. Taking \(T=e^{X_*}T_0\in SL(n)\) finishes.

This gives all covariance shapes, and in particular answers Bobkov's exact 2014 question affirmatively for arbitrary r>0 and every origin-symmetric convex C. It deliberately fixes only the eigenvalue shape up to scalar because that is the author's isotropy convention. A Euclidean ball is not special: B can be any fixed symmetric compact convex set for the original uncentered measure convention, or arbitrary convex B for centered covariance. No all-s simultaneously same T assertion, no monotonicity/uniqueness claim.
