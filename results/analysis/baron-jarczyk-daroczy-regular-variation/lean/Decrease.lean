import Phase
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
open Real Set
open scoped NNReal
namespace Dar
lemma periodic_lip {ψ : ℝ → ℝ} (h : Function.Periodic ψ 1) (hc : ContDiff ℝ 1 ψ) :
    ∃ L : ℝ≥0, LipschitzWith L ψ := by
  have hp : Function.Periodic (deriv ψ) 1 := by
    intro x
    rw [← deriv_comp_add_const ψ 1 x,show (fun t => ψ (t+1))=ψ from funext h]
  obtain ⟨C,hC⟩ := (hp.compact_of_continuous one_ne_zero (hc.continuous_deriv le_rfl)).exists_bound_of_continuousOn
    continuous_id.continuousOn
  refine ⟨Real.toNNReal C,lipschitzWith_of_nnnorm_deriv_le (hc.differentiable (by decide)) ?_⟩
  intro x
  change ‖deriv ψ x‖ ≤ (Real.toNNReal C : ℝ)
  exact (hC _ (mem_range_self x)).trans (Real.le_coe_toNNReal C)
lemma seed_drop {ψ : ℝ → ℝ} {L : ℝ≥0} {m R x y : ℝ}
    (hl : LipschitzWith L ψ) (hm : 0 < m) (hb : ∀ t, m ≤ ψ t)
    (hr : 2 ≤ R) (hlr : (L:ℝ) ≤ m*log R*log 2) (hx : R ≤ x) (hy : x ≤ y) :
    ψ (phase y)/y ≤ ψ (phase x)/x := by
  have rx : 2 ≤ x := hr.trans hx
  have ry := rx.trans hy
  have xr : 0 < R := by linarith
  have xp := xr.trans_le hx
  have yp := xp.trans_le hy
  have lx := Real.log_pos (by linarith : 1<x)
  have ly := Real.log_pos (by linarith : 1<y)
  have l2 := log_two_pos
  have lxy := log_le_log xp hy
  have p : phase x ≤ phase y := by
    rw [phase_eq rx,phase_eq ry]
    exact div_le_div_of_nonneg_right (log_le_log lx lxy) l2.le
  have gap : x*(phase y-phase x)*(log x*log 2) ≤ y-x := by
    rw [phase_eq ry,phase_eq rx,← sub_div]
    have a := log_le_sub_one_of_pos (div_pos ly lx)
    rw [log_div ly.ne' lx.ne'] at a
    have b := log_le_sub_one_of_pos (div_pos yp xp)
    rw [log_div yp.ne' xp.ne'] at b
    have ha : (log (log y)-log (log x))*log x ≤ log y-log x :=
      (mul_le_mul_of_nonneg_right a lx.le).trans (le_of_eq (by field_simp <;> ring))
    have hb' : (log y-log x)*x ≤ y-x :=
      (mul_le_mul_of_nonneg_right b xp.le).trans (le_of_eq (by field_simp <;> ring))
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ha xp.le).trans hb')
    field_simp <;> ring
  have he := hl.dist_le_mul (phase y) (phase x)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr p)] at he
  have leL : (L:ℝ) ≤ m*log x*log 2 :=
    hlr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_le_log xr hx) hm.le) l2.le)
  have hh := (le_abs_self _).trans he
  rw [div_le_div_iff₀ yp xp]
  linarith only [mul_le_mul_of_nonneg_right hh xp.le,
    mul_le_mul_of_nonneg_right leL (mul_nonneg xp.le (sub_nonneg.mpr p)),
    mul_le_mul_of_nonneg_left gap hm.le,
    mul_le_mul_of_nonneg_right (hb (phase x)) (sub_nonneg.mpr hy)]
end Dar
