# Rotational Crofton uniqueness

## Theorem
Let 1≤q<n and let φ be an O(q)-invariant real-valued Hausdorff-continuous function on all nonempty compact convex subsets of R^q, with φ(∅)=0. Its SO(n)-compatible extensions φ_L are defined on every q-plane by an orthogonal identification. If
    ∫_{L∈G(n,q)} φ_L(K∩L) dν_q(L)=0
for every nonempty compact convex K⊂R^n, then φ=0. Thus any two continuous SO(n)-compatible measurement functions giving the same rotational Crofton integral for every compact convex K must coincide, without further restrictions. If an empty-set convention was not imposed, the singleton K={x} for x≠0 meets almost no L and forces φ(∅)=0 for a kernel function.

A stronger formulation: continuity may be weakened to Borel measurability and boundedness on the hyperspace of all subsets of each fixed compact ball, plus continuity at I of Q↦φ(Q^{-1/2}M) on the positive definite matrices, separately for every compact convex M. Without this last continuity, the proof still yields φ(Q^{-1/2}M)=0 for Lebesgue-a.e. positive definite Q for each fixed M, not necessarily every M pointwise. All results also apply componentwise to finite-dimensional invariant (not rotation-covariant) outputs. If the null hypothesis is only for origin-containing bodies with origin interior, then the same proof with M containing origin interior determines φ on those M; continuity includes those with origin at the boundary by Minkowski thickening. Main all-K theorem not limited to this.

## Proof
### 1. Random matrix representing a section
Fix E=R^q×{0} in R^n, r=n−q, and identify E with R^q. For Haar L∈G(n,q), let P=P_E P_L|_E, a q×q symmetric matrix. Almost surely P is positive definite (P_E|_L is invertible). Choose the orthogonal complement L^⊥ as the column span of a Haar orthonormal r-frame in R^n and write X∈R^{q×r} for its top block. Then P=I_q−XX^T, and X has density on the matrix ball X^TX<I_r
    c_{q,r} det(I_r−X^TX)^{-1/2}
with respect to Lebesgue measure on R^{q×r}. Note this is valid even q>r or q<r: the determinant is also det(I_q−XX^T), and no full-dimensional density for P itself is asserted.

Self-contained derivation of the block law. Form an n×r standard real Gaussian Z=[U;Y] with U of shape q×r, Y square r×r, independent. Almost surely S=Z^TZ>0 and ZS^{-1/2} is an orthonormal frame with Haar-invariant law, by O(n) invariance and uniqueness of the invariant probability on the frame manifold. Its span is Haar L^⊥, and X=US^{-1/2}. The Gram matrix W=Y^TY has density c exp(−tr W/2) det(W)^{-1/2} on the positive definite r×r symmetric cone. This is the standard square real Wishart law: Gram–Schmidt Y=OR upper triangular with positive diagonal R_ii, whose diagonal squares are chi-square variables with r−i+1 degrees, and above-diagonal entries independent standard normals. The triangular density is constant times exp(−tr R^TR/2)∏R_ii^{r−i}; the Cholesky change W=R^TR has Jacobian 2^r∏R_ii^{r+1−i}, leaving ∏R_ii^{-1}=det(W)^{-1/2}. Independence of U,Y and S=U^TU+W thus gives joint density (U,S)
    c exp(−tr S/2) det(S−U^TU)^{-1/2} 1_{S>U^TU}.
In U=XS^{1/2}, each of the q rows has Jacobian det(S)^{1/2}; det(S−U^TU)=det S det(I_r−X^TX). Therefore joint density (X,S) factors as
    c exp(−tr S/2) det S^{(q−1)/2} det(I_r−X^TX)^{-1/2}.
Its domain is the product S>0, X^TX<I_r, proving the claimed law. The block Y is invertible a.s. and X^TX<I_r a.s., yielding P>0.

### 2. Bounded cylinder-ball tests
Fix an arbitrary nonempty compact convex M⊂R^q and R>0; let B be the Euclidean unit ball in the relevant dimension. For an invertible q×q matrix g test the compact convex body
    K_g={z∈R^n : P_E z∈gM, |z|≤R}.
If empty its null integral is automatic by φ(∅)=0. Otherwise the hypothesis applies, without any interior assumption. For almost every L, the projection map B_L=P_E|_L (matrix after orthonormal coordinates in L) is invertible, with B_L B_L^T=P. The preimage of gM within L is B_L^{-1}gM. Its Gram matrix is
    (B_L^{-1}g)^T(B_L^{-1}g)=g^T P^{-1}g.
By the polar decomposition and orthogonal invariance of the measurement, φ_L(K_g∩L) equals φ((g^T P^{-1}g)^{1/2} M∩ RB_q). The radius truncation is preserved by the left orthogonal change; this is exactly why a ball rather than a product truncation is used.

Write Q=(g^Tg)^{-1}=g^{-1}g^{-T}>0, V=g^{-1}X, and Q'=g^{-1}P g^{-T}=Q−VV^T. The matrix in the measurement is (Q')^{-1/2}. Conversely varying g (e.g. g=Q^{-1/2}) covers all positive definite Q. Under X=gV, dX=|det g|^r dV, and
    det P=|det g|² det Q',  X^TX<I_r iff Q−VV^T>0.
Thus the zero average for K_g is precisely
    0 = c_{q,r} |det g|^{r−1} ∫_{Q−VV^T>0} det(Q−VV^T)^{-1/2}
                 φ((Q−VV^T)^{-1/2}M∩RB_q) dV .
The prefactor is strictly positive and may be dropped.

Define on the whole space Sym_q
    F(Q)=det(Q)^{-1/2} φ(Q^{-1/2}M∩RB_q) for Q>0,
    F(Q)=0 otherwise.
Then the preceding identity says for every Q>0,
    ∫_{R^{q×r}} F(Q−VV^T) dV=0.                    (★)
The same is true for Q not positive definite, since subtracting a positive semidefinite matrix cannot produce a positive definite one. Consequently (★) holds on all Sym_q, not just the cone.

All integrals and measurability are legitimate. The Hausdorff hyperspace of nonempty compact convex subsets of RB_q is compact by Blaschke selection, so |φ| is bounded there (extend with 0 for the empty set). On SPD, the map Q↦Q^{-1/2}M∩RB_q into this hyperspace augmented by isolated empty set is Borel. Indeed the distance from any fixed point to this intersection, with distance +∞ if empty, is lower semicontinuous by compactness of RB_q, continuity of Q^{-1/2}, and closedness of M: a finite liminf is attained along a subsequence of nearest points, whose limit belongs to the limiting intersection. Distances at a countable dense subset of RB_q determine the Hausdorff topology on its nonempty compact-set hyperspace, and emptiness is also Borel. Thus F is Borel. Its absolute value is bounded by C det(Q)^{-1/2} on SPD. In particular for every H>0,
    ∫_{Sym_q} |F(Q)| e^{-tr(HQ)} dQ < ∞,
by the same square q×q Wishart density argument and positive smallest eigenvalue of H. This is also local integrability including the edge of the cone.

### 3. Laplace injectivity, and recovery of the original profile
For any H>0 multiply (★) by e^{-tr(HQ)} and integrate over Sym_q. Fubini is justified absolutely, because changing Q=Z+VV^T, factorizing nonnegative integrals, gives
    ∫∫ |F(Q−VV^T)| e^{-tr(HQ)} dQ dV
      = [∫ |F(Z)| e^{-tr(HZ)} dZ] [∫ e^{-tr(HVV^T)}dV] < ∞.
The second factor is the strictly positive Gaussian integral π^{qr/2} det(H)^{-r/2}, by integration of r independent q-dimensional columns. Consequently (★) yields
    ∫_{Sym_q} F(Z)e^{-tr(HZ)} dZ = 0  for every H>0.
Uniqueness of the multivariate Laplace transform implies F=0 a.e. For completeness, this transform is holomorphic on the complex symmetric-matrix tube with Re H positive definite (local exponential domination of all derivatives follows from the same weighted integrability with a smaller positive minimum eigenvalue). Since it vanishes on the open real cone, it vanishes on that connected tube by the holomorphic identity theorem, or iterated one-variable identity theorems near a real point and analytic continuation. Fix H_0>0 and evaluate at H_0+iT for real symmetric T; this is the Fourier transform on Sym_q of the integrable function F(Z)e^{-tr(H_0 Z)} with the nondegenerate trace pairing. Fourier injectivity gives F=0 a.e.

Now choose R>max_{x∈M}|x|, which is finite, and if necessary R>0 strictly for M={0}. On a neighborhood of Q=I the entire Q^{-1/2}M lies strictly inside RB_q, so F(Q)=det(Q)^{-1/2}φ(Q^{-1/2}M) there. This is continuous by Hausdorff continuity (or the weaker orbit continuity at I suffices). Thus F=0 a.e. on that neighborhood implies F(I)=φ(M)=0. M was arbitrary, including lower-dimensional and origin-excluding profiles. Every φ_L is a conjugate of φ, so all vanish.

If only Borel local boundedness assumed, the same argument with each positive integer R, then countable union of null sets, gives φ(Q^{-1/2}M)=0 a.e. on SPD (for each Q eventually the profile is entirely inside RB). Pointwise recovery then specifically uses orbit continuity at identity. No claim discontinuous arbitrary kernel vanishes pointwise.

## Why this is distinct
The question concerns a *universal* kernel on the space of all convex section profile functionals, not the reconstruction of a single convex body from its sections. The argument does not assume scalar valuation structure or polynomial approximation. It uses fixed-origin test cylinders truncated by a common ball, a Haar rectangular-frame block and an additive positive-cone convolution. In contrast, affine Crofton averaging integrates translations as well, admits nonuniqueness even for some valuations, and cannot be substituted in (★). No new theorem on affine-flats, arbitrary space forms, tensor covariance, or discontinuous functionals is claimed.


