import Calc
import Weight
import Renorm
import Weak
import RefTransfer
open Filter Topology Set NormedSpace
namespace Helson
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {E : Set ℂ} (M : ShiftModel (Y:=Y) E)
abbrev G := weightL.comp M.J
abbrev NewSpace := Renorm.Space (G M)
def e : Y ≃L[ℂ] NewSpace M := Renorm.equiv (G M)
def U (n : ℤ) : NewSpace M →L[ℂ] NewSpace M := (e M).toContinuousLinearMap.comp ((M.S n).toLinearIsometry.toContinuousLinearMap.comp (e M).symm.toContinuousLinearMap)
@[simp] lemma U_e (n : ℤ) (y : Y) : U M n (e M y)=e M (M.S n y) := by
  change e M (M.S n ((e M).symm (e M y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
lemma U_zero (x : NewSpace M) : U M 0 x=x := by
  obtain ⟨y,rfl⟩ := (e M).surjective x
  rw [U_e,M.zero]
lemma U_add (n m : ℤ) (x : NewSpace M) : U M n (U M m x)=U M (n+m) x := by
  obtain ⟨y,rfl⟩ := (e M).surjective x
  rw [U_e,U_e,U_e,M.add]
lemma e_norm (y : Y) : ‖e M y‖=‖y‖+‖weighted (M.J y)‖ := Renorm.new_norm _ y
lemma e_lower (y : Y) : ‖y‖≤‖e M y‖ := by rw [e_norm]; exact le_add_of_nonneg_right (norm_nonneg _)
abbrev L : ℝ := 1+2*‖M.J‖
lemma Lpos : 0 < L M := by positivity
lemma e_upper (y : Y) : ‖e M y‖ ≤ L M * ‖y‖ := by
  rw [e_norm]
  calc
    ‖y‖+‖weighted (M.J y)‖ ≤ ‖y‖+2*‖M.J y‖ := by gcongr; exact weighted_bound _
    _ ≤ ‖y‖+2*(‖M.J‖*‖y‖) := by gcongr; exact M.J.le_opNorm _
    _ = _ := by unfold L; ring
lemma U_upper (n : ℤ) (x : NewSpace M) : ‖U M n x‖≤L M*‖x‖ := by
  obtain ⟨y,rfl⟩ := (e M).surjective x
  rw [U_e]
  calc
    ‖e M (M.S n y)‖ ≤ L M*‖M.S n y‖ := e_upper M _
    _ ≤ L M*‖e M y‖ := by rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_left (e_lower M _) (Lpos M).le
lemma U_lower (n : ℤ) (x : NewSpace M) : (L M)⁻¹*‖x‖≤‖U M n x‖ := by
  have h := U_upper M (-n) (U M n x)
  rw [U_add,neg_add_cancel,U_zero] at h
  rw [← div_eq_inv_mul,div_le_iff₀ (Lpos M)]
  simpa only [mul_comm] using h
lemma U_strict (x : NewSpace M) (hx : x≠0) : ‖U M 1 x‖<‖x‖ := by
  obtain ⟨y,rfl⟩ := (e M).surjective x
  have hy : y≠0 := by intro h; rw [h,map_zero] at hx; exact hx rfl
  have hJy : M.J y≠0 := fun h=>hy (M.inj (h.trans (map_zero _).symm))
  rw [U_e,e_norm,e_norm,LinearIsometryEquiv.norm_map,M.equivariant]
  exact add_lt_add_right (weighted_strict _ hJy) _
lemma new_ref (hr : Reflexive Y) : Reflexive (NewSpace M) := HelsonAux.ref_transfer hr (e M)
lemma U_weak (hr : Reflexive Y) (x : NewSpace M) (F : NewSpace M →L[ℂ] ℂ) :
    Tendsto (fun n : ℤ=>F (U M n x)) cofinite (𝓝 0) := by
  obtain ⟨y,rfl⟩ := (e M).surjective x
  have h := weak_from_coords hr M.J M.inj (fun n=>M.S n y) ⟨‖y‖,fun n=>le_of_eq ((M.S n).norm_map y)⟩
    (fun k=>by simp only [M.equivariant]; exact shift_coord_tendsto _ _) (F.comp (e M).toContinuousLinearMap)
  change Tendsto (fun n : ℤ=> F (e M (M.S n y))) cofinite (𝓝 0) at h
  simpa only [U_e] using h
end
end Helson
