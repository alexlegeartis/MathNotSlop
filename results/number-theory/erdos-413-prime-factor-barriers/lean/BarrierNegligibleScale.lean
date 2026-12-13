import BarrierMertensWindow
import Mathlib.Analysis.SpecialFunctions.Exp
open Filter Topology
namespace OSP.Erdos413

theorem log_x_over_scale_sq :
    Tendsto (fun x : ℕ => Real.log (x:ℝ)/(scaleL x)^2) atTop atTop := by
  refine ((Real.tendsto_exp_div_pow_atTop 2).comp scaleL_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
  have H : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  change Real.exp (scaleL x)/(scaleL x)^2 = _
  rw [show Real.exp (scaleL x)=Real.log (x:ℝ) from Real.exp_log H]

theorem power_error_below_loglog {c : ℝ} (hc : 0<c) (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, Real.exp (-c*Real.log (x:ℝ)) ≤ Real.exp (-B*(scaleL x)^2) := by
  filter_upwards [log_x_over_scale_sq.eventually_ge_atTop (B/c),scaleL_atTop.eventually_gt_atTop 0]
    with x hx hL
  have h := (le_div_iff₀ (pow_pos hL 2)).mp hx
  have hh := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc,mul_comm c,div_mul_cancel₀ _ hc.ne'] at hh
  exact Real.exp_le_exp.mpr (by linarith only [hh])

theorem exp_loss_eventually {α : Type*} {l : Filter α} {A Q : α → ℝ} {β : ℝ}
    (hA : ∀ᶠ x in l, 0<A x) (hQ : ∀ᶠ x in l, 0<Q x)
    (h : Tendsto (fun x => Real.log (A x)/Q x) l (𝓝 β)) (δ : ℝ) (hd : 0<δ) :
    ∀ᶠ x in l, Real.exp ((β-δ)*Q x) ≤ A x ∧ A x ≤ Real.exp ((β+δ)*Q x) := by
  filter_upwards [hA,hQ,(tendsto_order.1 h).1 (β-δ) (by linarith),
    (tendsto_order.1 h).2 (β+δ) (by linarith)] with x ha hq hl hu
  have H := (lt_div_iff₀ hq).mp hl
  have J := (div_lt_iff₀ hq).mp hu
  exact ⟨(Real.exp_le_exp.mpr H.le).trans_eq (Real.exp_log ha),
    (Real.exp_log ha).symm.trans_le (Real.exp_le_exp.mpr J.le)⟩

#print axioms power_error_below_loglog
#print axioms exp_loss_eventually
end OSP.Erdos413
