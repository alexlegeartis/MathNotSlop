import Core
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace HardyPower
open Filter Topology MeasureTheory Set Real
open scoped ENNReal
noncomputable section

def G (a x:ℝ) : ℂ := (a:ℂ)/((a:ℂ)-(x:ℂ)*Complex.I)^2
lemma den_norm (a x:ℝ) : ‖(a:ℂ)-(x:ℂ)*Complex.I‖^2=a^2+x^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring
lemma den_ne {a:ℝ} (ha:0<a) (x:ℝ) : (a:ℂ)-(x:ℂ)*Complex.I≠0 := by
  intro H
  have E := congrArg Complex.re H
  simp [Complex.sub_re,Complex.mul_re] at E
  linarith
lemma G_cont {a:ℝ} (ha:0<a) : Continuous (G a) := by
  unfold G
  exact continuous_const.div ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow 2)
    (fun x=>pow_ne_zero _ (den_ne ha x))
lemma G_norm {a:ℝ} (ha:0<a) (x:ℝ) : ‖G a x‖=a/(a^2+x^2) := by
  rw [G,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,den_norm]
lemma norm_scaled {a:ℝ} (ha:0<a) (x:ℝ) : a/(a^2+x^2)=a⁻¹*(1+(a⁻¹*x)^2)⁻¹ := by
  have H : a^2+x^2≠0 := by positivity
  have H' : 1+(a⁻¹*x)^2≠0 := by positivity
  field_simp [ha.ne', H,H']
  <;> ring
lemma G_integrable {a:ℝ} (ha:0<a) : Integrable (G a) volume := by
  apply (integrable_norm_iff (G_cont ha).aestronglyMeasurable).mp
  have H := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul a⁻¹
  apply H.congr
  exact Eventually.of_forall fun x=>by change a⁻¹*(1+(a⁻¹*x)^2)⁻¹=‖G a x‖; rw [G_norm ha,norm_scaled ha]
lemma G_L1 {a:ℝ} (ha:0<a) : L1norm volume (G a)=π := by
  unfold L1norm
  simp_rw [G_norm ha,norm_scaled ha]
  rw [integral_const_mul]
  rw [Measure.integral_comp_inv_mul_left (fun y:ℝ=>(1+y^2)⁻¹) a,abs_of_pos ha,integral_univ_inv_one_add_sq]
  simp [smul_eq_mul,←mul_assoc,inv_mul_cancel₀ ha.ne']

/-- The nonnegative Fourier profile, including the zero value at the origin. -/
def φ (a t:ℝ) : ℂ := ((2*π*a*max t 0*exp (-a*max t 0):ℝ):ℂ)
lemma φ_cont (a:ℝ) : Continuous (φ a) := by unfold φ; fun_prop
lemma φ_nonneg (a t:ℝ) (ha:0≤a) : 0≤(φ a t).re := by
  unfold φ
  rw [Complex.ofReal_re]
  positivity
lemma φ_neg {a t:ℝ} (ht:t≤0) : φ a t=0 := by simp [φ,max_eq_right ht]
lemma φ_pos {a t:ℝ} (ht:0≤t) : φ a t=((2*π*a*t*exp (-a*t):ℝ):ℂ) := by simp [φ,max_eq_left ht]

lemma FT_continuous {μ:Measure ℝ} {f:ℝ→ℂ} (hf:Integrable f μ) : Continuous (FT μ f) := by
  unfold FT
  apply continuous_of_dominated (bound:=fun x=>‖f x‖)
  · intro ξ; exact (phase_mul_int hf (-ξ)).aestronglyMeasurable
  · intro ξ; exact Eventually.of_forall fun x=>by rw [norm_mul,phase_norm,mul_one]
  · exact hf.norm
  · exact Eventually.of_forall fun x=>continuous_const.mul ((phase_cont_freq x).comp continuous_neg)
end
end HardyPower
