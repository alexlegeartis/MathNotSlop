import Decrease
import Asymmetry
import LevelProof
import Scaling
import ScaleBody
import Companion

open Set Metric MeasureTheory Real
noncomputable section
namespace NP
theorem scale_surface_checked : ScaleSurface := by
  intro K s hK hs
  exact ⟨good_dilate hK hs,scale_F K hs⟩

/-- Problem 149, exact strict reversal, under the explicitly sourced
  classical surface geometry, area and first-variation results. -/
theorem nikliborc149 (eg : EllipsoidGeometry) (sa : SurfaceAreaFacts)
    (fv : LocalFirstVariation) : Q149 :=
  problem149 eg sa fv scale_surface_checked

/-- The surfaces are genuinely tangent: a common supporting plane at 0,
  and no other contact. All reciprocal-distance integrals are integrable. -/
theorem nikliborc149_contact (eg : EllipsoidGeometry) (sa : SurfaceAreaFacts)
    (fv : LocalFirstVariation) :
    ∃ K L : Set V, GoodBody K ∧ GoodBody L ∧ K ⊆ L ∧
      frontier K ∩ frontier L = {0} ∧ Fsurf L < Fsurf K ∧
      Integrable weight (area K) ∧ Integrable weight (area L) ∧
      ∃ ℓ : V →L[ℝ] ℝ, ℓ ≠ 0 ∧ (∀ x ∈ L, ℓ x ≤ 0) ∧ (∀ x ∈ K, ℓ x ≤ 0) := by
  obtain ⟨K,L,hK,hL,hsub,hc,hlt⟩ := nikliborc149 eg sa fv
  have h0 : (0:V) ∈ frontier K ∩ frontier L := by rw [hc]; simp
  have iK : Integrable weight (area K) := by
    change Integrable (fun x : V => ‖x‖⁻¹) (area K)
    simpa only [dist_zero_left] using (sa K hK).2.2 (0:V)
  have iL : Integrable weight (area L) := by
    change Integrable (fun x : V => ‖x‖⁻¹) (area L)
    simpa only [dist_zero_left] using (sa L hL).2.2 (0:V)
  exact ⟨K,L,hK,hL,hsub,hc,hlt,iK,iL,common_support hL hsub h0.2⟩

/-- Problem 150's two conclusions both fail for a smooth positive
  surface density on a smooth positively curved compact convex body. -/
theorem nikliborc150 (st : Stability) (gp : GreenRepresentation) : Q150 :=
  problem150 regular_level st gp

/-- Actual exterior formula for all points of norm > 2; positive smooth
  density, non-invariant boundary and explicit unequal antipodal poles. -/
theorem nikliborc150_smooth (st : Stability) (gp : GreenRepresentation) :
    ∃ K : Set V, GoodBody K ∧ ∃ f : V → ℝ,
      (∀ x ∈ frontier K, ContDiffAt ℝ (⊤ : ℕ∞) f x ∧ 0 < f x) ∧
      (∀ y : V, 2 < ‖y‖ → potential K f y = ‖y‖⁻¹) ∧
      reflect '' frontier K ≠ frontier K ∧
      north ∈ frontier K ∧ south ∈ frontier K ∧ f south < f north :=
  problem150_smooth regular_level st gp

/-- The earlier related-work observation is classical and conditional:
  on a separately reflection-symmetric surface, continuous densities are
  determined by the far exterior layer, and hence inherit its symmetry. -/
theorem nikliborc_conditional (li : LayerExteriorInjective) {K : Set V}
    (hK : GoodBody K) (hs : reflect '' frontier K = frontier K)
    {f : V → ℝ} (hf : ContinuousOn f (frontier K))
    (hpot : ∃ r > 0, ∀ y : V, r < ‖y‖ →
      potential K f (reflect y) = potential K f y) :
    ∀ x ∈ frontier K, f (reflect x) = f x :=
  conditional_density_symmetry li hK hs hf hpot
end NP

#check NP.nikliborc149
#check NP.nikliborc149_contact
#check NP.nikliborc150
#check NP.nikliborc150_smooth
#check NP.nikliborc_conditional
#print axioms NP.unique_contact
#print axioms NP.regular_level
#print axioms NP.convex_derivative_le
#print axioms NP.scale_F
#print axioms NP.good_dilate
#print axioms NP.scale_surface_checked
#print axioms NP.top_weight_deriv
#print axioms NP.coeff_cont_at
#print axioms NP.derivative_decrease
#print axioms NP.bump_decrease
#print axioms NP.dilate_nested_contact
#print axioms NP.problem149
#print axioms NP.nikliborc149
#print axioms NP.nikliborc149_contact
#print axioms NP.lap_H
#print axioms NP.grad_poles
#print axioms NP.lap_u
#print axioms NP.grad_u
#print axioms NP.H_bound
#print axioms NP.stable_energy
#print axioms NP.corrector_on_level
#print axioms NP.density_poles
#print axioms NP.asymmetry
#print axioms NP.problem150_smooth
#print axioms NP.problem150
#print axioms NP.nikliborc150_smooth
#print axioms NP.nikliborc150
#print axioms NP.area_reflect
#print axioms NP.potential_reflect
#print axioms NP.common_support
#print axioms NP.conditional_density_symmetry
#print axioms NP.nikliborc_conditional
