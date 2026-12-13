import BarrierCRTSlack
open Filter Topology
namespace OSP.Erdos413

theorem crt_integer_transfer_error (C : ℝ) (hC : 0<C) :
    ∀ᶠ x : ℕ in atTop, ∀ m r K : ℕ,
    0<m → (m:ℝ)≤C*scaleL x → ((K+r:ℕ):ℝ)≤(C/5)*(scaleL x)^2 →
    ((r+1:ℕ):ℝ)*((m:ℝ)*upperIndex C (scaleL x))^(K+r)/(x:ℝ)
      ≤ Real.exp (-(7/10)*Real.log (x:ℝ)) := by
  filter_upwards [(scaleL_atTop.eventually (crt_exponent_budget C hC)),
    eventually_gt_atTop (1:ℕ),
    ((upperIndex_atTop hC).comp scaleL_atTop).eventually_gt_atTop 0] with x hx h1 hei
  intro m r K hm hmb hkr
  have Hx : (0:ℝ)<x := Nat.cast_pos.mpr (zero_lt_one.trans h1)
  have HLog : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast h1)
  have Hm : (0:ℝ)<(m:ℝ)*upperIndex C (scaleL x) := mul_pos
    (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hei)
  have Hr : (0:ℝ)<((r+1:ℕ):ℝ) := by positivity
  have Hp := mul_pos Hr (pow_pos Hm (K+r))
  apply (Real.log_le_log_iff (div_pos Hp Hx) (Real.exp_pos _)).1
  rw [Real.log_div Hp.ne' Hx.ne',Real.log_mul Hr.ne' (pow_ne_zero _ Hm.ne'),Real.log_pow,
    Real.log_exp]
  have H := hx m r K hm hmb hkr
  have HH : Real.exp (scaleL x)=Real.log (x:ℝ) := Real.exp_log HLog
  rw [HH] at H
  linarith only [H]

#print axioms crt_integer_transfer_error
end OSP.Erdos413
