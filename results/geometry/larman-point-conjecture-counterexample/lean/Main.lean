import EuclidSmooth
import Dimensions
open scoped InnerProductSpace
namespace Larman
noncomputable section

/-- All stated properties of the fixed quartic body, in standard real Euclidean four-space.
The local graph certificate and the actual outward normal derivative are supplied below. -/
theorem quartic_counterexample :
    (∀ x : E4, x∈KE ↔ x 0^2+x 1^2+x 2^2+x 3^2+(x 0^2+x 1^2)^2≤1) ∧
    ConvexBodyE KE ∧ StrictConvex ℝ KE ∧ (∀ x : E4, x∈KE ↔ -x∈KE) ∧
    (∀ x : E4, x∈interior KE → LarmanE KE x) ∧
    LarmanE KE (e p) ∧ ¬ RevolutionE KE (e p) ∧
    RevolutionE KE (e q) ∧ e q ≠ 0 ∧
    ¬ EllipsoidE KE ∧ ¬ BodyRevE KE :=
  ⟨KE_formula,KE_convexBody,KE_strictConvex,KE_central,all_larman_E,
    larman_forward (every_larman p_int),
    fun h => p_not_revolution (revolution_backward h),
    revolution_forward q_revolution,e_ne_zero q_noncentral,KE_not_Ellipsoid,KE_not_BodyRev⟩

/-- Smooth local graphs, regular level set and positivity of the actual outward-normal
derivative in each nonzero tangent direction. The latter is the second fundamental form. -/
theorem regular_positive_boundary :
    ContDiff ℝ ⊤ FE ∧ frontier KE={x | FE x=1} ∧
    (∀ x∈frontier KE, fderiv ℝ FE x ≠ 0 ∧ ⟪normalE x,normalE x⟫_ℝ=1 ∧ 0<⟪normalE x,x⟫_ℝ) ∧
    (∀ x∈frontier KE, ALocalGraph (e.symm x) ∨ ALocalGraph (swapA (e.symm x)) ∨
      BLocalGraph (e.symm x) ∨ BLocalGraph (swapB (e.symm x))) ∧
    (∀ x∈frontier KE, ∀ v : E4, fderiv ℝ FE x v=0 → v≠0 →
      HasDerivAt (fun t : ℝ => ⟪normalE (x+t • v),v⟫_ℝ) (II_E x v) 0 ∧ 0<II_E x v) := by
  refine ⟨FE_cd,frontier_KE_level,?_,?_,?_⟩
  · intro x hx
    exact ⟨FE_regular hx,normalE_unit hx,normalE_outward hx⟩
  · exact fun _ hx => E_smooth_chart hx
  · exact fun _ hx _ ht hv => E_positive_curvature hx ht hv

end
end Larman

#check Larman.quartic_counterexample
#check Larman.regular_positive_boundary
#check Larman.conjecture2_false_E4
#check Larman.theorem1_false_E4
#check Larman.mirror_affine_plane
#check Larman.sections_half_turn_E
#check Larman.section_mirrors
#check Larman.faulty_implication_example
#print axioms Larman.quartic_counterexample
#print axioms Larman.regular_positive_boundary
#print axioms Larman.conjecture2_false_E4
#print axioms Larman.theorem1_false_E4
#print axioms Larman.K_compact
#print axioms Larman.K_strictConvex
#print axioms Larman.K_central
#print axioms Larman.p_int
#print axioms Larman.q_int
#print axioms Larman.q_noncentral
#print axioms Larman.coordEquiv
#print axioms Larman.coord_inner
#print axioms Larman.KE_formula
#print axioms Larman.frontier_level
#print axioms Larman.smooth_boundary
#print axioms Larman.fderiv_gradient
#print axioms Larman.line_second
#print axioms Larman.Hess_lower
#print axioms Larman.positive_normal_deriv
#print axioms Larman.E_positive_curvature
#print axioms Larman.normalE_unit
#print axioms Larman.normalE_outward
#print axioms Larman.E_smooth_chart
#print axioms Larman.two_mirrors
#print axioms Larman.every_larman
#print axioms Larman.q_revolution
#print axioms Larman.refl_isometry
#print axioms Larman.fixed_refl
#print axioms Larman.mirror_affine_plane
#print axioms Larman.sections_half_turn_E
#print axioms Larman.half_turn
#print axioms Larman.boundary_image
#print axioms Larman.even8
#print axioms Larman.even4
#print axioms Larman.mirror_even
#print axioms Larman.axis_only
#print axioms Larman.section_mirrors
#print axioms Larman.y_mirror
#print axioms Larman.z_mirror
#print axioms Larman.p_not_revolution
#print axioms Larman.not_Ellipsoid
#print axioms Larman.not_BodyRev
#print axioms Larman.KE_not_Ellipsoid
#print axioms Larman.KE_not_BodyRev
#print axioms Larman.faulty_implication_example
