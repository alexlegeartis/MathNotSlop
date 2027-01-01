import Interpolation
import Fourier
import Mathlib.Analysis.Normed.Module.HahnBanach
open Filter Topology Set NormedSpace TopologicalSpace
open scoped Pointwise ComplexOrder
namespace Helson
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
lemma absBall (r : ℝ) : AbsConvex ℂ (Metric.closedBall (0:Z) r) := by
  refine ⟨balanced_closedBall_zero,?_⟩
  intro x hx y hy a b ha hb hab
  rcases Complex.nonneg_iff.mp ha with ⟨ha',hai⟩
  rcases Complex.nonneg_iff.mp hb with ⟨hb',hbi⟩
  have ea : a = (a.re:ℂ) := Complex.ext (by simp) (by simp [← hai])
  have eb : b = (b.re:ℂ) := Complex.ext (by simp) (by simp [← hbi])
  have na : ‖a‖=a.re := by calc
    ‖a‖=‖(a.re:ℂ)‖ := congrArg norm ea
    _=a.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha']
  have nb : ‖b‖=b.re := by calc
    ‖b‖=‖(b.re:ℂ)‖ := congrArg norm eb
    _=b.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb']
  have hs : a.re+b.re=1 := by simpa using congrArg Complex.re hab
  simp only [Metric.mem_closedBall,dist_zero_right] at hx hy ⊢
  calc
    ‖a • x+b • y‖ ≤ ‖a • x‖+‖b • y‖ := norm_add_le _ _
    _ ≤ a.re*r+b.re*r := by rw [norm_smul,norm_smul,na,nb]; exact add_le_add (mul_le_mul_of_nonneg_left hx ha') (mul_le_mul_of_nonneg_left hy hb')
    _ = r := by rw [← add_mul,hs,one_mul]
lemma hull_invariant (K : Set Z) (V : Z ≃ₗᵢ[ℂ] Z)
    (hV : ∀ z, V z ∈ K ↔ z ∈ K) (z : Z) : V z ∈ closedAbsConvexHull ℂ K ↔ z ∈ closedAbsConvexHull ℂ K := by
  let W := closedAbsConvexHull ℂ K
  have hw : AbsConvex ℂ W := absConvex_convexClosedHull
  have hclosed : IsClosed W := isClosed_closedAbsConvexHull
  have H (U : Z ≃ₗᵢ[ℂ] Z) (hU : ∀ z, U z ∈ K ↔ z∈K) : W ⊆ U ⁻¹' W := by
    apply closedAbsConvexHull_min
    · intro x hx
      exact subset_closedAbsConvexHull ((hU x).mpr hx)
    · refine ⟨?_,?_⟩
      · exact hw.1.mulActionHom_preimage U.toLinearEquiv.toLinearMap.toMulActionHom
      · exact hw.2.linear_preimage U.toLinearEquiv.toLinearMap
    · exact hclosed.preimage U.continuous
  constructor
  · intro hz
    have H' (x : Z) : V.symm x∈K ↔ x∈K := by simpa only [LinearIsometryEquiv.apply_symm_apply] using (hV (V.symm x)).symm
    simpa only [Set.mem_preimage,LinearIsometryEquiv.symm_apply_apply] using H V.symm H' hz
  · intro hz; exact H V hV hz
lemma hull_bounded (K : Set Z) (r : ℝ) (hK : K⊆Metric.closedBall 0 r) : Bornology.IsBounded (closedAbsConvexHull ℂ K) :=
  Metric.isBounded_closedBall.subset (closedAbsConvexHull_min hK (absBall r) Metric.isClosed_closedBall)
lemma hull_separable (K : Set Z) (hK : K.Countable) : IsSeparable (closedAbsConvexHull ℂ K) := by
  let P := Submodule.span ℂ K
  have H : IsSeparable (P : Set Z) := hK.isSeparable.span
  apply H.closure.mono
  apply closedAbsConvexHull_min (subset_trans Submodule.subset_span subset_closure) _ isClosed_closure
  have hP : AbsConvex ℂ (P : Set Z) := ⟨fun a ha => by rintro x ⟨y,hy,rfl⟩; exact P.smul_mem a hy,fun x hx y hy a b ha hb hab => P.add_mem (P.smul_mem a hx) (P.smul_mem b hy)⟩
  exact hP.closure
end
end Helson
