import Normal
import RationalField
open Filter Topology
namespace Synge
noncomputable section
def t : ℂ := -1/2
def S (z : ℂ) : ℂ := normalSum t g z
def V (z : ℂ) : ℂ := z*(S z-H z)
def P (z : ℂ) : ℂ := 2*Complex.sin (theta+z)*Complex.cos (theta+z)^3
def Xgerm (z : ℂ) : ℂ := P z*S z
lemma t_norm : ‖t‖<1 := by unfold t; rw [norm_div,norm_neg,norm_one]; norm_num
lemma g_analytic : AnalyticAt ℂ g 0 := by
  unfold g
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · simp only [add_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) sintheta_ne) (pow_ne_zero _ costheta_ne)
lemma H_analytic : AnalyticAt ℂ H 0 := by
  unfold H
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · rw [zero_sub,← neg_div]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ sinnegpi3_ne)
lemma S_analytic : AnalyticAt ℂ S 0 := (normal_analytic t_norm g_analytic).1
lemma S_shift : ∀ᶠ z in 𝓝 (0:ℂ), S z=g z+t*S (t*z) :=
  (normal_analytic t_norm g_analytic).2.mono fun z hz => hz.2
lemma mul_tendsto (a : ℂ) : Tendsto (fun z : ℂ => a*z) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun z : ℂ => a*z) 0 := by fun_prop
  simpa only [mul_zero] using hc.tendsto
lemma twice_shift : ∀ᶠ z in 𝓝 (0:ℂ), 4*S (4*z)-S z=4*g (4*z)-2*g (-2*z) := by
  filter_upwards [(mul_tendsto 4).eventually S_shift,(mul_tendsto (-2)).eventually S_shift] with z h4 hm
  change S (4*z)=g (4*z)+t*S (t*(4*z)) at h4
  change S (-2*z)=g (-2*z)+t*S (t*(-2*z)) at hm
  have h1 : t*(4*z) = -2*z := by unfold t; ring
  have h2 : t*(-2*z)=z := by unfold t; ring
  rw [h1] at h4
  rw [h2] at hm
  rw [h4,hm]
  unfold t
  ring
lemma V_shift : (fun z => V (4*z)-V z) =ᶠ[𝓝 (0:ℂ)] B := by
  filter_upwards [twice_shift] with z hz
  change 4*z*(S (4*z)-H (4*z))-z*(S z-H z)=B z
  unfold B
  calc
    _ = z*((4*S (4*z)-S z)-4*H (4*z)+H z) := by ring
    _ = _ := by rw [hz]
lemma V_analytic : AnalyticAt ℂ V 0 := analyticAt_id.mul (S_analytic.sub H_analytic)
lemma P_analytic : AnalyticAt ℂ P 0 := by unfold P; fun_prop
lemma Xgerm_analytic : AnalyticAt ℂ Xgerm 0 := P_analytic.mul S_analytic
lemma rf_P0 : RF0 P := by
  unfold P
  have hs := rf_sin_linear 1 theta
  have hc := rf_cos_linear 1 theta
  simpa using rf_mul (rf_mul (rf_const 2) hs) (rf_pow hc 3)
lemma rf_P : RF P := RF0_RF rf_P0
lemma P_ne : P 0≠0 := by
  unfold P
  rw [add_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) sintheta_ne) (pow_ne_zero _ costheta_ne)
lemma rf_H0 : RF H := RF0_RF (by simpa using rf_H 1)
end
end Synge
