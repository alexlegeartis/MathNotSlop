import Growth
import Binomial
open Filter Set Topology Asymptotics
noncomputable section
namespace Stevic

theorem increment_expansion {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    Big 0 3 (fun n => d x (n+1) - (1+r*d x n+C2 r*(d x n)^2/x n+C3 r*(d x n)^3/(x n)^2)) := by
  have hd := d_bounded h hr hr1
  have hx := reciprocal_big (lower_linear h hr.le)
  obtain ⟨Cd,hCd,hdb⟩ := Big.bound hd
  obtain ⟨Cx,hCx,hxb⟩ := Big.bound hx
  have hz : Big 0 1 (fun n=> d x n/x n) := by
    have H := Big.mul hd hx
    apply Big.congr H
    exact Eventually.of_forall (fun n=> by ring)
  have hz0 := Big.tendsto_zero hz (by decide)
  have ht := (binomial4 r).comp_tendsto hz0
  obtain ⟨C,hC⟩ := Asymptotics.IsBigO.bound ht
  apply Big.of_bound (max C 0 * Cd^4 * Cx^3)
  filter_upwards [hC,hdb,hxb, eventually_ge_atTop (1:ℕ)] with n hn hdn hxn hn1
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp := h.1 n
  have hC0 := le_max_right C 0
  simp only [W,pow_zero,div_one,one_mul] at hdn hxn ⊢
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_pow] at hn
  rw [abs_of_pos (one_div_pos.mpr hp)] at hxn
  have hbound := hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (abs_nonneg _) _))
  have he : d x (n+1)-(1+r*d x n+C2 r*(d x n)^2/x n+C3 r*(d x n)^3/(x n)^2) =
      x n*((1-d x n/x n)^(-r) - bp r (d x n/x n)) := by
    rw [d_step_new h hn1]
    unfold C2 C3 bp
    field_simp [hp.ne']
    ring
  rw [he,abs_mul,abs_of_pos hp]
  calc
    _ ≤ x n*(max C 0*|d x n/x n|^4) := mul_le_mul_of_nonneg_left hbound hp.le
    _ = max C 0*|d x n|^4*(1/x n)^3 := by
      rw [abs_div,abs_of_pos hp]
      field_simp [hp.ne'] <;> ring
    _ ≤ max C 0*Cd^4*(Cx/(n:ℝ))^3 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by simp [W] at hdn; exact hdn) _) hC0)
        (pow_le_pow_left₀ (one_div_pos.mpr hp).le (by simpa [div_eq_mul_inv] using hxn) _) (by positivity) (by positivity)
    _ = _ := by ring

end Stevic
