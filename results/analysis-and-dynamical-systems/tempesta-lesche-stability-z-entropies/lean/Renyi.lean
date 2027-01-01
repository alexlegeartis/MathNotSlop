import ExampleLogs
import H
import HighEndpoint
namespace ZE
open Set Real
lemma renyi_fail (G : GroupLog) (e : ∀ x : ℝ, 0 < x → G.L x = Real.log x) :
    ¬Dilation G ∧ ¬FiniteEndpoint G := by
  constructor
  · intro d
    obtain ⟨A,ha,r,hr,g⟩ := dilation_global G d
    let y := Real.log A / (r-1) + 1
    have ep := Real.exp_pos y
    have ap : 0 < A := by linarith
    have z := g (Real.exp y) ep
    unfold h at z
    rw [e _ (by positivity), e _ (by positivity)] at z
    have b := Real.log_le_log (show 0 < 1+A*Real.exp y by positivity)
      (show 1+A*Real.exp y ≤ A*(1+Real.exp y) by linarith)
    rw [Real.log_mul ap.ne' (by positivity)] at b
    have u := Real.log_le_log ep (show Real.exp y ≤ 1+Real.exp y by linarith)
    rw [Real.log_exp] at u
    have v := mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hr.le)
    unfold y at v
    rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr hr).ne'] at v
    linarith
  · rintro ⟨b,hb⟩
    have hp := Real.exp_pos (b-1)
    have z : b ≤ G.L (Real.exp (b-1)) := hb ⟨_,hp,rfl⟩
    rw [e _ hp,Real.log_exp] at z
    linarith
end ZE
