import BarrierFactorialSlack
open Filter Topology
namespace OSP.Erdos413

theorem factorial_tail_at_scale {α : Type*} {l : Filter α} (A Q : α → ℝ) (r : α → ℕ)
    (ε : ℝ) (hε : 0<ε)
    (hQ : ∀ᶠ x in l, 0<Q x)
    (hA0 : ∀ᶠ x in l, 0≤A x)
    (hA : Tendsto (fun x => A x/Q x) l (𝓝 ε))
    (hr : ∀ᶠ x in l, 100*(1+ε)*Q x ≤ (r x:ℝ)) :
    ∀ᶠ x in l,
      Real.exp (A x)*(A x)^(r x)/(r x).factorial ≤ Real.exp (-(2*(1+ε))*Q x) := by
  filter_upwards [hQ,hA0,(tendsto_order.1 hA).2 (2*(1+ε)) (by linarith),hr]
    with x hq h0 hU hR
  have H := (div_lt_iff₀ hq).mp hU
  have Hq : 0<(1+ε)*Q x := mul_pos (by linarith) hq
  have Hr : (0:ℝ)<r x := by linarith only [Hq,hR]
  have h16 : 16*A x≤(r x:ℝ) := by linarith only [H,Hq,hR]
  have HF := factorial_overflow_exp h0 (Nat.cast_pos.mp Hr) h16
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left HF (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [H,Hq,hR])

#print axioms factorial_tail_at_scale
end OSP.Erdos413
