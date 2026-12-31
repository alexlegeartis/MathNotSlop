import Hyperbolic
import ProfileIndex
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

theorem Sratio_ge_one {t:ℝ} (ht:0<t) : 1≤Sratio t := by
  rw [Sratio_eq ht.ne']
  exact (le_div_iff₀ ht).mpr (by simpa using (Sgt ht).le)

theorem Sratio_le_exp {t:ℝ} (ht:0<t) : Sratio t≤Real.exp t := by
  have H : MonotoneOn (fun x:ℝ=>x*Real.exp x-S x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) ((continuous_id.mul Real.continuous_exp).sub sinh_cont).continuousOn
    · intro x hx
      exact (((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).sub (sinh_deriv x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have Hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).sub (sinh_deriv x)
      rw [Hd.deriv]
      change 0≤1*Real.exp x+x*Real.exp x-C x
      nlinarith [C_le_exp hx.le,mul_nonneg hx.le (Real.exp_pos x).le]
  have H' := H (show (0:ℝ)∈Ici 0 by simp) ht.le ht.le
  norm_num at H'
  rw [Sratio_eq ht.ne']
  exact (div_le_iff₀ ht).mpr (by linarith)

theorem R1_log_bound (t:Pos) : |w Sratio t|≤1 := by
  have H := Real.log_nonneg (Sratio_ge_one t.2)
  unfold w
  rw [abs_of_nonneg (div_nonneg H t.2.le)]
  apply (div_le_iff₀ t.2).mpr
  have H' := Real.log_le_log (Sratio_pos t.2.le) (Sratio_le_exp t.2)
  rw [Real.log_exp] at H'
  simpa using H'

theorem S_ge_exp_quarter {t:ℝ} (ht:1≤t) : Real.exp t/4≤S t := by
  have H := Real.add_one_le_exp (2*t)
  have he : Real.exp (2*t)=Real.exp t*Real.exp t := by rw [two_mul,Real.exp_add]
  have hp := Real.exp_pos (-t)
  have h2 : (2:ℝ)≤Real.exp (2*t) := by linarith
  have h := mul_le_mul_of_nonneg_right h2 hp.le
  rw [← Real.exp_add,show 2*t+(-t)=t by ring] at h
  rw [Real.sinh_eq]
  linarith

theorem R1_lower {t:ℝ} (ht:1≤t) :
    1-Real.log 4/t-Real.log t/t≤Real.log (Sratio t)/t := by
  have hp : 0<t := by linarith
  have hS := Spos hp
  have H := Real.log_le_log (show 0<Real.exp t/4 by positivity) (S_ge_exp_quarter ht)
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp] at H
  rw [Sratio_eq hp.ne',Real.log_div hS.ne' hp.ne']
  apply (le_div_iff₀ hp).mpr
  field_simp [hp.ne']
  nlinarith

theorem R1_lower_limit :
    Tendsto (fun t:ℝ=>1-Real.log 4/t-Real.log t/t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t:ℝ=>Real.log 4/t) atTop (𝓝 0) := by
    have H := (tendsto_const_nhds : Tendsto (fun _:ℝ=>Real.log 4) atTop (𝓝 (Real.log 4))).mul (tendsto_inv_atTop_zero : Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0))
    simpa [div_eq_mul_inv] using (H : Tendsto (fun t:ℝ=>Real.log 4*t⁻¹) atTop (𝓝 (Real.log 4*0)))
  have h2 : Tendsto (fun t:ℝ=>Real.log t/t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  simpa using ((tendsto_const_nhds.sub h1).sub h2 : Tendsto _ _ (𝓝 ((1:ℝ)-0-0)))

theorem R1_amplitude : amplitude Sratio=1 := by
  have hb := amp_bdd R1_log_bound
  apply le_antisymm (amp_le R1_log_bound)
  apply le_of_tendsto R1_lower_limit
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hp : 0<t := by linarith
  calc
    1-Real.log 4/t-Real.log t/t ≤ Real.log (Sratio t)/t := R1_lower ht
    _ ≤ |w Sratio ⟨t,hp⟩| := le_abs_self _
    _ ≤ amplitude Sratio := amp_bound hb ⟨t,hp⟩

theorem R1_index : profileIndex Sratio=1 := by
  rw [index_reciprocal Sratio_zero (fun t=>Sratio_pos) (amp_bdd R1_log_bound),R1_amplitude]
  simp
end Raissouli
