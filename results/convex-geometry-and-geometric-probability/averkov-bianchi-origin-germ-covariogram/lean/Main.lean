import Closure
import Nets

open Set Metric Filter
open scoped Topology
namespace Covariogram

/-- Equality in some genuine neighborhood of the origin, not merely
equality of values or of derivatives in selected directions. -/
theorem germ_iff_eventuallyEq {d : ℕ} (K H : Body d) :
    Germ K H ↔ covar K =ᶠ[𝓝 (0:E d)] covar H := by
  constructor
  · rintro ⟨ε,hε,h⟩
    have hev : ∀ᶠ x in 𝓝 (0:E d),x∈ball 0 ε := ball_mem_nhds (0:E d) hε
    exact hev.mono
      (fun x hx=>h x (by simpa [mem_ball,dist_zero_right] using hx))
  · intro h
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨ε,hε,fun x hx=>he (by simpa [mem_ball,dist_zero_right] using hx)⟩

/-- Averkov–Bianchi's origin-neighborhood question (all dimensions d≥3).
The explicit classical-input parameters are: surface-area measure
theorems; Izmestiev's offset-volume Hessian; connectedness of a convex
polytope's ridge-adjacency graph; smooth approximation; centroid,
brightness and Blaschke compactness; and John's ellipsoid theorem.
No input assumes rigidity, density of good polytopes or closedness of
the exceptional competitor sets. -/
theorem generic_local_covariogram {d : ℕ} (hd : 3≤d) (A : AreaTheory d)
    (T : CompactTheory d)
    (hessian : ∀ {K : Body d} {n : ℕ} (P : PolyData K n),Nonempty (HessianData P))
    (connected : ∀ {K : Body d} {n : ℕ} (P : PolyData K n) (i j : Fin n),
      Relation.ReflTransGen (Ridge P) i j)
    (smooth_dense : Dense {L : Body d|Smooth L})
    (john : ∀ K,Nonempty (JohnData T K)) :
    ∃ U : Set (Body d), U∈residual (Body d) ∧ Dense U ∧
      ∀ K∈U,∀ H : Body d,
        covar K =ᶠ[𝓝 (0:E d)] covar H → ∃ a : E d,
        carrier H=transSet (carrier K) a ∨ carrier H=transSet (pointOpp (carrier K)) a := by
  letI : LocallyCompactSpace (Body d) := body_locallyCompact T
  have hdense : Dense {K : Body d|Good K} := dense_good smooth_dense (all_generic_nets hd)
  have hrig : ∀ K∈{K : Body d|Good K},Rigid K := fun K hK H hg =>
    good_rigid A hessian connected (poly_nonempty hd) hK hg
  have hres : {K : Body d|Rigid K}∈residual (Body d) :=
    residual_rigidity Rigid (fun p : ℕ×ℕ=>Bad T p.1 p.2)
      (fun p=>bad_closed hd T john p.1 p.2) (bad_cover T) {K|Good K} hdense
      (fun K hK p hbad=>bad_not_rigid T p.1 p.2 hbad (hrig K hK))
  refine ⟨{K|Rigid K},hres,dense_of_mem_residual hres,?_⟩
  intro K hK H h
  exact hK H ((germ_iff_eventuallyEq K H).2 h)
end Covariogram

#print axioms Covariogram.recover_offdiag
#print axioms Covariogram.recover_trace
#print axioms Covariogram.orientation
#print axioms Covariogram.covar_expansion
#print axioms Covariogram.germ_derivative_unique
#print axioms Covariogram.finite_atomic_ext
#print axioms Covariogram.AreaTheory.even_from_germ
#print axioms Covariogram.good_rigid
#print axioms Covariogram.dense_good
#print axioms Covariogram.all_generic_nets
#print axioms Covariogram.john_uniform
#print axioms Covariogram.bad_closed
#print axioms Covariogram.body_locallyCompact
#print axioms Covariogram.generic_local_covariogram
