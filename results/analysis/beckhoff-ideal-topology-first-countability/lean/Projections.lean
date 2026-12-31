import Seminorms
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Sphere (H : Type) [NormedAddCommGroup H] := {v : H // ‖v‖=1}
/-- Rank-one correction deleting the line v. Mathlib inner product
is complex-linear in the second coordinate. -/
def projection (v w : H) (d : ℂ) : H→ₗ[ℂ]H where
  toFun y := y-(⟪w,y⟫_ℂ/d) • v
  map_add' x y := by
    simp only [inner_add_right,add_div,add_smul]
    abel
  map_smul' c y := by
    simp only [RingHom.id_apply,inner_smul_right,mul_div_assoc,smul_sub,smul_smul]
@[simp] theorem projection_apply (v w : H) (d : ℂ) (y : H) :
    projection v w d y = y-(⟪w,y⟫_ℂ/d) • v := rfl
theorem projection_ker {v w : H} (hd : ⟪w,v⟫_ℂ≠0) (y : H) :
    projection v w (⟪w,v⟫_ℂ) y=0 ↔ ∃ z : ℂ, y=z • v := by
  constructor
  · intro h
    exact ⟨_,sub_eq_zero.mp h⟩
  · rintro ⟨z,rfl⟩
    simp [inner_smul_right,hd]
def orth (v : Sphere H) : H→ₗ[ℂ]H := projection v.val v.val 1
theorem own_inner (v : Sphere H) : ⟪v.val,v.val⟫_ℂ=1 := inner_self_eq_one_of_norm_eq_one v.2
theorem orth_ker (v : Sphere H) (y : H) :
    orth v y=0 ↔ ∃ z : ℂ, y=z • v.val := by
  unfold orth
  rw [← own_inner v]
  exact projection_ker (by rw [own_inner]; norm_num) _
theorem orth_contract (v : Sphere H) (y : H) : ‖orth v y‖≤‖y‖ := by
  let z := ⟪v.val,y⟫_ℂ • v.val
  have he : orth v y = y-z := by simp [orth,z]
  have hi : ⟪v.val,y-z⟫_ℂ=0 := by simp [z,inner_sub_right,inner_smul_right,v.2]
  have horth : ⟪z,y-z⟫_ℂ=0 := by simp [z,inner_smul_left,hi]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z (y-z) horth
  have hadd : z+(y-z)=y := by abel
  rw [hadd,← he] at hp
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith only [hp,sq_nonneg ‖z‖])
theorem orth_cont_in_v (y : H) : Continuous (fun v : Sphere H => orth v y) := by
  have hin : Continuous (fun v : Sphere H => ⟪v.val,y⟫_ℂ) :=
    continuous_inner.comp (continuous_subtype_val.prodMk continuous_const)
  have heq : (fun v : Sphere H => orth v y) = fun v => y-⟪v.val,y⟫_ℂ • v.val := by
    funext v; simp [orth]
  rw [heq]
  exact continuous_const.sub (hin.smul continuous_subtype_val)
theorem projection_norm_bound (v : Sphere H) {w : H} {d : ℂ}
    (hd : 0<‖d‖) (hw : ‖w‖≤2) {r : ℝ} (hr : 0<r) (hdr : r≤‖d‖) (y : H) :
    ‖projection v.val w d y‖≤(1+2/r)*‖y‖ := by
  rw [projection_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_div,v.2,mul_one,add_mul,one_mul]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) w y
  have h2 : ‖⟪w,y⟫_ℂ‖ ≤ 2*‖y‖ := h1.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have h3 := div_le_div_of_nonneg_right h2 hd.le
  have h4 : 2*‖y‖/‖d‖ ≤ 2*‖y‖/r := div_le_div_of_nonneg_left (by positivity) hr hdr
  linarith only [h3,h4,show 2*‖y‖/r = 2/r*‖y‖ by ring]
end
end Beckhoff
