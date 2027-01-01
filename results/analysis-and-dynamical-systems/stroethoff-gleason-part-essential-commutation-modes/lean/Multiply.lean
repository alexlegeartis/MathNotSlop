import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
open MeasureTheory Filter
namespace Stroethoff
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ} {C : ℝ}
lemma exists_multiplyLp (hm : AEStronglyMeasurable F μ) (hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ,
      ⇑(T f) =ᵐ[μ] fun x => F x * f x := by
  have mem (f : Lp ℂ 2 μ) : MemLp (fun x => F x * f x) 2 μ := by
    apply (Lp.memLp f).of_le_mul (c:=C) (hm.mul (Lp.memLp f).1)
    filter_upwards [hb] with x hx
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let T (f : Lp ℂ 2 μ) := (mem f).toLp (fun x => F x * f x)
  have E (f : Lp ℂ 2 μ) : ⇑(T f) =ᵐ[μ] fun x => F x * f x := (mem f).coeFn_toLp
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [E (f+g),Lp.coeFn_add f g,Lp.coeFn_add (T f) (T g),E f,E g] with x ha hc hd he hf
      simp only [ha,hc,hd,Pi.add_apply,he,hf,mul_add]
    map_smul' := by
      intro c f
      change T (c • f) = c • T f
      apply Lp.ext
      filter_upwards [E (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (T f),E f] with x ha hc hd he
      simp only [ha,hc,hd,Pi.smul_apply,he,smul_eq_mul,mul_left_comm] }
  have hL (f : Lp ℂ 2 μ) : ‖L f‖ ≤ C * ‖f‖ := by
    change ‖T f‖ ≤ _
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [E f,hb] with x he hx
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact ⟨L.mkContinuous C hL,E⟩
end Stroethoff
