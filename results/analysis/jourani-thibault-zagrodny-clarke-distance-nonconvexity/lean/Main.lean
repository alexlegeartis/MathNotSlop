import Scope

noncomputable section
namespace JTZ
open Set Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Data
variable (d : Data H)

/-- F has a convex finite restriction to the solid ellipsoid. With the
indicator of K extended by +∞, this is precisely the convexity in the note. -/
theorem F_convex : ConvexOn ℝ d.K d.F := by
  refine ⟨d.convex_K,?_⟩
  intro x hx y hy a b ha hb hab
  have he : a=1-b := by linarith
  rw [he]
  simp only [smul_eq_mul]
  unfold F
  rw [quad_mix d.B d.B_symm]
  have H := mul_nonneg (mul_nonneg hb (show 0≤1-b by linarith)) (d.B_nonneg (x-y))
  linarith

theorem F_strictConvex (hne : d.NoTopEigen) : StrictConvexOn ℝ d.K d.F := by
  refine ⟨d.convex_K,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have he : a=1-b := by linarith
  rw [he]
  simp only [smul_eq_mul]
  unfold F
  rw [quad_mix d.B d.B_symm]
  have H := mul_pos (mul_pos hb (show 0<1-b by linarith)) (d.B_pos hne (sub_ne_zero.mpr hxy))
  linarith

/-- All principal theorem conclusions in the exact literal Hilbert dual
form; the general criterion is spectral_iff/published_spectral_criterion. -/
theorem spectral_positive_companions [CompleteSpace H]
    (wc : WeakCompactness H) (hne : d.NoTopEigen) :
    (∀ x : H, ClarkeSubdiffDual (distSq d.S) x=
        {toDual ℝ H ((2:ℝ) • x-(2:ℝ) • d.optim wc ((2:ℝ) • x))}) ∧
    ({x : H | ¬ ∃ z,Nearest d.S x z}=d.B '' interior d.K) ∧
    (∀ x z w : H, Nearest d.S x z → Nearest d.S x w → z=w) ∧
    RegularAnalyticLevel d.S := by
  refine ⟨?_,d.nonproximal_locus wc hne,fun x z w=>d.nearest_unique wc hne,d.analytic_hypersurface⟩
  intro x
  rw [clarke_dual_image,d.clarke_singleton wc hne,image_singleton]

end Data

/-- Literal negative answer to the 2013 question after Corollary 4.6,
accepted manuscript p.45: a nonempty norm-closed set in a Banach space
with uniformly Gâteaux differentiable norm need not be convex even if
the Clarke dual subdifferential of squared distance is singleton at
every point. The counterexample lies in the actual real ℓ². -/
theorem original_question_negative (wc : WeakCompactness L2) :
    UniformGateauxNorm L2 ∧
    ∃ S : Set L2, S.Nonempty ∧ IsClosed S ∧ ¬ Convex ℝ S ∧
      (∀ x : L2,∃ φ : StrongDual ℝ L2,ClarkeSubdiffDual (distSq S) x={φ}) := by
  refine ⟨hilbert_uniformGateaux,diagonal.S,diagonal.nonempty_S,diagonal.closed_S,
    diagonal.nonconvex_S,?_⟩
  intro x
  exact (clarke_dual_singleton_iff _ _).mpr ⟨_,diagonal.clarke_singleton wc diagonal_no_eigen x⟩

/-- The actual example with every geometric and metric-projection
companion in the pinned note, including literal weak nonclosedness,
real-analytic regular level set, scaled basis sequence and lack
of metric projection at zero. -/
theorem diagonal_all_companions (wc : WeakCompactness L2) :
    diagonal.S.Nonempty ∧ IsClosed diagonal.S ∧
    (∃ C : ℝ,∀ z∈diagonal.S,‖z‖≤C) ∧ ¬ Convex ℝ diagonal.S ∧
    RegularAnalyticLevel diagonal.S ∧
    (¬ IsClosed ((toWeakSpace ℝ L2) '' diagonal.S : Set (WeakSpace ℝ L2))) ∧
    (∀ x : L2,∃ φ : StrongDual ℝ L2, ClarkeSubdiffDual (distSq diagonal.S) x={φ}) ∧
    distSq diagonal.S 0=1 ∧ (¬ ∃ z,Nearest diagonal.S 0 z) ∧
    (∀ x z w : L2,Nearest diagonal.S x z→Nearest diagonal.S x w→z=w) ∧
    (∀ n,scaledBasis n∈diagonal.S) ∧ WeakTends scaledBasis 0 ∧ (0:L2)∉diagonal.S := by
  refine ⟨diagonal.nonempty_S,diagonal.closed_S,⟨_,diagonal.bound_S⟩,
    diagonal.nonconvex_S,diagonal.analytic_hypersurface,diagonal_not_weakly_closed wc,
    ?_,diagonal_distance_zero,diagonal_no_nearest_zero wc,
    fun x z w=>diagonal.nearest_unique wc diagonal_no_eigen,
    scaledBasis_mem,scaledBasis_weak_zero wc,diagonal.zero_not_S⟩
  intro x
  exact (clarke_dual_singleton_iff _ _).mpr ⟨_,diagonal.clarke_singleton wc diagonal_no_eigen x⟩

/-- The literal universal assertion is false already in ℓ². -/
theorem original_converse_false (wc : WeakCompactness L2) :
    ¬ (∀ S : Set L2,S.Nonempty→IsClosed S→
      (∀ x : L2,∃ φ : StrongDual ℝ L2,ClarkeSubdiffDual (distSq S) x={φ})→Convex ℝ S) := by
  intro h
  obtain ⟨_,S,hs,hclosed,hnot,hC⟩ := original_question_negative wc
  exact hnot (h S hs hclosed hC)

/-- The diagonal operator is self-adjoint in the standard Mathlib
operator sense, not merely a formal coefficient array. -/
theorem diagonal_selfadjoint : IsSelfAdjoint diagA :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr diagA_symm

/-- The stated unsquared distance at zero is exactly one as well. -/
theorem diagonal_distance_at_zero : Metric.infDist (0:L2) diagonal.S=1 := by
  have H := diagonal_distance_zero
  unfold distSq at H
  have hn := Metric.infDist_nonneg (x:=(0:L2)) (s:=diagonal.S)
  nlinarith

#print axioms quad_eq_zero_imp
#print axioms Data.unit_rayleigh_exists
#print axioms weak_quad_lower
#print axioms weak_null_of_quad
#print axioms Data.recovery_sequence
#print axioms Data.F_convex
#print axioms Data.F_strictConvex
#print axioms Data.max_exists
#print axioms Data.max_unique
#print axioms Data.conjugates_equal
#print axioms Data.val_lipschitz
#print axioms Data.val_convex_subdiff
#print axioms Data.optim_weak_tends
#print axioms Data.distance_src_conjugate
#print axioms Data.distance_conjugate
#print axioms upper_iff_seq
#print axioms Data.val_strict
#print axioms Data.distance_strict
#print axioms Data.clarke_singleton
#print axioms Data.top_eigen_not_singleton
#print axioms Data.spectral_iff
#print axioms published_spectral_criterion
#print axioms Data.interior_K
#print axioms Data.interior_max_stationary
#print axioms Data.nonproximal_locus
#print axioms Data.nearest_unique
#print axioms clarke_dual_singleton_iff
#print axioms quad_analytic
#print axioms quad_derivative
#print axioms Data.analytic_hypersurface
#print axioms Data.analytic_level_split
#print axioms weakTends_iff_topology
#print axioms weak_nonclosed_of_sequence
#print axioms diagA
#print axioms diag_norm
#print axioms diagonal_selfadjoint
#print axioms diagonal_distance_at_zero
#print axioms diagonal_no_eigen
#print axioms scaledBasis_mem
#print axioms scaledBasis_weak_zero
#print axioms hilbert_uniformGateaux
#print axioms Data.spectral_positive_companions
#print axioms original_question_negative
#print axioms diagonal_all_companions
#print axioms original_converse_false
#check published_spectral_criterion
#check original_question_negative
#check diagonal_all_companions
end JTZ
