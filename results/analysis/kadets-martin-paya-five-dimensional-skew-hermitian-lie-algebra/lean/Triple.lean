import Base
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
open scoped InnerProductSpace
namespace KMP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma saturate {w x : E} {M : ℝ} (hm : 0 < M)
    (hx : ‖x‖ = 1) (hw : ‖w‖ ≤ M) (h : ⟪w,x⟫_ℝ = M) : w = M • x := by
  have hg : ‖w - M • x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,h,norm_smul,Real.norm_eq_abs,abs_of_pos hm,hx]
    nlinarith [mul_self_le_mul_self (norm_nonneg w) hw]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (w - M • x)]) (norm_nonneg _)))

lemma CompactBracket.maxTriple (B : CompactBracket E) (h : ∃ a b, B.br a b ≠ 0) :
    ∃ (M : ℝ) (x y z : E), 0 < M ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧
    ⟪x,y⟫_ℝ = 0 ∧ ⟪y,z⟫_ℝ = 0 ∧ ⟪z,x⟫_ℝ = 0 ∧
    B.br x y = M • z ∧ B.br y z = M • x ∧ B.br z x = M • y := by
  obtain ⟨a,b,hab⟩ := h
  have ha : a ≠ 0 := by
    intro e
    apply hab
    simpa [e] using B.smul_left (0:ℝ) a b
  have hb : b ≠ 0 := by
    intro e
    apply hab
    simpa [e] using B.smul_right (0:ℝ) a b
  let S := Metric.sphere (0:E) 1
  have un (u : E) (hu : u ≠ 0) : ‖u‖⁻¹ • u ∈ S := by
    simp only [S,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)
  have hc : IsCompact S := isCompact_sphere _ _
  obtain ⟨⟨x,y⟩,hxy,hm⟩ := (hc.prod hc).exists_isMaxOn
    ⟨(‖a‖⁻¹ • a,‖b‖⁻¹ • b),un a ha,un b hb⟩ B.cont.norm.continuousOn
  let M := ‖B.br x y‖
  have bound (u v : E) (hu : u ∈ S) (hv : v ∈ S) : ‖B.br u v‖ ≤ M :=
    hm (show (u,v) ∈ S ×ˢ S from ⟨hu,hv⟩)
  have pos : 0 < M := by
    refine lt_of_lt_of_le (norm_pos_iff.mpr ?_) (bound _ _ (un a ha) (un b hb))
    rw [B.smul_left,B.smul_right]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr ha))
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hb)) hab)
  let z := M⁻¹ • B.br x y
  have hz : z ∈ S := un _ (norm_pos_iff.mp pos)
  have unit (u : E) (hu : u ∈ S) : ‖u‖ = 1 := by simpa [S,Metric.mem_sphere] using hu
  have hx := unit x hxy.1
  have hy := unit y hxy.2
  have hz' := unit z hz
  have xy : B.br x y = M • z := (smul_inv_smul₀ pos.ne' _).symm
  have ax : ⟪B.br x y,z⟫_ℝ = M := by
    rw [xy,real_inner_smul_left,real_inner_self_eq_norm_sq,hz'];simp
  have ay := (B.cyclic x y z).symm.trans ax
  have az := (B.cyclic y z x).symm.trans ay
  have yz := saturate pos hx (bound y z hxy.2 hz) ay
  have zx := saturate pos hy (bound z x hz hxy.1) az
  have ort (u v w : E) (e : B.br u v = M • w) : ⟪v,w⟫_ℝ = 0 := by
    have t := B.cyclic u v v
    rw [e,real_inner_smul_left,B.alt,inner_zero_left] at t
    rw [real_inner_comm]
    exact (mul_eq_zero.mp t).resolve_left pos.ne'
  exact ⟨M,x,y,z,pos,hx,hy,hz',ort z x y zx,ort x y z xy,ort y z x yz,xy,yz,zx⟩
end KMP
