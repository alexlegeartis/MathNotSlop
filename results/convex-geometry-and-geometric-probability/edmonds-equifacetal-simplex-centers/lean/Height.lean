import Mathlib.Geometry.Euclidean.Incenter
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.Tactic
open Affine Finset
namespace Edmonds
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n] (s : Simplex ℝ V n)
theorem gradient_height (i : Fin (n+1)) (g : V)
    (hg : g ∈ vectorSpan ℝ (Set.range s.points))
    (he : ∀ j, i ≠ j → inner ℝ (s.points i - s.points j) g = 1) :
    s.height i * ‖g‖ = 1 := by
  let w := s.points i - s.altitudeFoot i
  let z := s.height i ^ 2 • g - w
  have hw : w ∈ vectorSpan ℝ (Set.range s.points) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (subset_affineSpan ℝ _ (Set.mem_range_self i)) (s.altitudeFoot_mem_affineSpan i)
  have hz : z ∈ vectorSpan ℝ (Set.range s.points) :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hg) hw
  have horth : ∀ x ∈ vectorSpan ℝ (Set.range s.points), inner ℝ x z = 0 := by
    rw [vectorSpan_eq_span_vsub_set_left ℝ (Set.mem_range_self i)]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_,⟨j,rfl⟩,rfl⟩ := hx
      change inner ℝ (s.points i - s.points j) z = 0
      by_cases h : i=j
      · subst j; simp
      have hh : inner ℝ (s.points i - s.points j) w = s.height i ^ 2 :=
        s.inner_vsub_vsub_altitudeFoot_eq_height_sq h
      unfold z
      rw [inner_sub_right,real_inner_smul_right,he j h,hh,mul_one,sub_self]
    | zero => simp
    | add x y _ _ a b => rw [inner_add_left,a,b,add_zero]
    | smul a x _ ih => rw [real_inner_smul_left,ih,mul_zero]
  have ez : z = 0 := inner_self_eq_zero.mp (horth z hz)
  have ew : s.height i ^ 2 • g = w := sub_eq_zero.mp ez
  have hn := congrArg (fun v : V => ‖v‖) ew
  have hh : ‖w‖ = s.height i := (dist_eq_norm _ _).symm
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hh] at hn
  exact mul_left_cancel₀ (s.height_pos i).ne' (by nlinarith)
theorem equal_gradient_height (g : Fin (n+1) → V)
    (hg : ∀ i, g i ∈ vectorSpan ℝ (Set.range s.points))
    (he : ∀ i j, i ≠ j → inner ℝ (s.points i - s.points j) (g i) = 1)
    (hc : ∀ i j, ‖g i‖ = ‖g j‖) :
    s.incenter = Finset.univ.centroid ℝ s.points := by
  have hall (i : Fin (n+1)) := gradient_height s i (g i) (hg i) (he i)
  have h (i j : Fin (n+1)) : s.height i = s.height j := by
    have a := hall i
    rw [hc i j] at a
    have h0 : ‖g j‖ ≠ 0 := by intro e; rw [e,mul_zero] at a; exact zero_ne_one a
    exact mul_right_cancel₀ h0 (a.trans (hall j).symm)
  rw [s.incenter_eq_affineCombination,Finset.centroid]
  congr 1
  funext i
  simp only [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
    Simplex.excenterWeightsUnnorm_empty_apply, Finset.centroidWeights, Function.const_apply]
  have hu : ∑ j, (s.height j)⁻¹ = ((Finset.univ : Finset (Fin (n+1))).card : ℝ) * (s.height i)⁻¹ := by
    trans ∑ _j : Fin (n+1), (s.height i)⁻¹
    · exact Finset.sum_congr rfl fun j _ => congrArg Inv.inv (h j i)
    · rw [Finset.sum_const,nsmul_eq_mul]
  rw [hu,mul_inv_rev,inv_inv]
  have hp := (s.height_pos i).ne'
  field_simp
end Edmonds
