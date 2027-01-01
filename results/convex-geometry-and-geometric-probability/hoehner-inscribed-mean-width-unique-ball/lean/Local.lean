import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Base
import Glue
import Mathlib.Tactic.Module
namespace Hoehner
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma sphere_line {x y z : U E} (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y)
    (a : ℝ) (ha : (z:E)-x = a • ((y:E)-x)) : False := by
  let v := (y:E)-(x:E)
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hy (Subtype.ext h))
  have h1 := norm_add_sq_real (x:E) v
  have h2 := norm_add_sq_real (x:E) (a • v)
  have e1 : (x:E)+v = y := by unfold v; abel
  have e2 : (x:E)+a • v = z := by rw [← show (z:E)-x = a • v from ha]; abel
  rw [e1,unit_norm,unit_norm] at h1
  rw [e2,unit_norm,unit_norm,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h2
  have hp : a * (a-1) * ‖v‖^2 = 0 := by
    linear_combination a * h1 - h2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))) with h|h
  · apply hz; apply Subtype.ext; simpa [h] using e2.symm
  · apply hzy; apply Subtype.ext; simpa [sub_eq_zero.mp h,e1] using e2.symm

lemma local_homothety [FiniteDimensional ℝ E] (hd : 3 ≤ Module.finrank ℝ E)
    {ε : ℝ} (he : 0<ε) (X : U E → E) (h : ∀ u v, dist u v<ε → chord X u v) :
    ∃ r : ℝ, ∃ t : E, ∀ u, X u=r • (u:E)+t := by
  letI : ConnectedSpace (U E) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by omega : 1 < Module.finrank ℝ E)) 0 zero_le_one)
  obtain ⟨w⟩ := (inferInstance : Nonempty (U E))
  let q : U E := ⟨-(w:E),by simp [Metric.mem_sphere]⟩
  letI : Nontrivial (U E) := ⟨w,q,by
    intro hw
    have hv : (w:E) = -(w:E) := congrArg Subtype.val hw
    have ht : (2:ℝ) • (w:E) = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact hv.symm
    have := (smul_eq_zero.mp ht).resolve_left (by norm_num)
    simpa [this] using unit_norm w⟩
  refine glue_affine X (show 0 < ε/2 by linarith) ?_
  intro x
  obtain ⟨y,hy,dy⟩ := second_point x (show 0 < ε/2 by linarith)
  obtain ⟨r,hr⟩ := h y x (by linarith)
  refine ⟨r,X x - r • (x:E),fun z dz => ?_⟩
  suffices H : X z-X x = r • ((z:E)-x) by
    rw [smul_sub] at H
    rw [← sub_add_cancel (X z) (X x),H]; abel
  by_cases hz : z=x
  · simp [hz]
  by_cases hzy : z=y
  · exact hzy.symm ▸ hr
  obtain ⟨s,hs⟩ := h z x (by linarith)
  obtain ⟨t,ht⟩ := h z y (by linarith [dist_triangle z x y,dist_comm x y])
  have key : (s-t) • ((z:E)-x) = (r-t) • ((y:E)-x) := by
    rw [sub_smul,sub_smul,← hs,← hr]
    rw [show (z:E)-(x:E) = ((z:E)-y)+((y:E)-x) by abel,smul_add,← ht]; abel
  by_cases hst : s=t
  · rw [hst,sub_self,zero_smul] at key
    have hrt := sub_eq_zero.mp ((smul_eq_zero.mp key.symm).resolve_right
      (sub_ne_zero.mpr (fun h => hy (Subtype.ext h))))
    rw [hrt,← hst]; exact hs
  exfalso
  apply sphere_line hy hz hzy ((s-t)⁻¹*(r-t))
  rw [mul_smul,← key,inv_smul_smul₀ (sub_ne_zero.mpr hst)]
end Hoehner
