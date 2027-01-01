import LLTDecay
import Inversion

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Lauritzen

def normalDensity (x:ℝ) : ℝ := Real.exp (-x^2/2)/Real.sqrt (2*Real.pi)
def oscillate (w v:ℝ) : ℂ := Complex.exp (-(w:ℂ)*(v:ℂ)*Complex.I)
lemma oscillate_norm (w v:ℝ) : ‖oscillate w v‖=1 := by rw [oscillate,Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]
lemma oscillate_cont (w:ℝ) : Continuous (oscillate w) := by unfold oscillate; fun_prop
lemma mul_osc_integrable {f:ℝ→ℂ} (hf:Integrable f) (w:ℝ) : Integrable (fun v=>f v*oscillate w v) := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (oscillate_cont w).aestronglyMeasurable)
  exact Eventually.of_forall fun v=>by
    change ‖f v*oscillate w v‖≤‖f v‖
    rw [norm_mul,oscillate_norm,mul_one]

-- Classical Gaussian Fourier identity, a standard exact theorem; mathlib
-- Analysis/SpecialFunctions/Gaussian/FourierTransform.lean theorem
-- fourierIntegral_gaussian, specialized b=1/2, t=-w.
-- The module is not present in the pinned compiled cache. This is separate
-- from, and much older than, the novel uniform lattice local-limit result.
def GaussianTransformPrior : Prop := ∀ w:ℝ,
    ∫ v:ℝ,gaussChar v*oscillate w v = ((2*Real.pi*normalDensity w:ℝ):ℂ)

lemma scaled_inversion (prior:ProductInversionPrior) {q:ℝ} (hq:0<q) {h n:ℕ} (hn:h<n) (t:ℤ) :
    ((sigma q h n*totalPMF q h n t:ℝ):ℂ) = (1/(2*Real.pi):ℝ)*
      (∫ v:ℝ,fullPsi q h n v*oscillate (((t:ℝ)-moment 1 q h n)/sigma q h n) v) := by
  let s:=sigma q h n
  let w:=((t:ℝ)-moment 1 q h n)/s
  let f:=fun v=>scaledPsi q h n v*oscillate w v
  have hs:0<s:=sigma_pos hq hn
  have hcomp (u:ℝ) : f (u*s)=psi q h n u*Complex.exp (-(((t:ℝ)-moment 1 q h n):ℝ)*(u:ℂ)*Complex.I) := by
    unfold f scaledPsi oscillate w
    have H : u*s/sigma q h n=u:=by change u*s/s=u; field_simp [hs.ne']
    rw [H]
    congr 2
    push_cast
    have H' : (s:ℂ)≠0:=by exact_mod_cast hs.ne'
    field_simp [H'] <;> ring
  have H := intervalIntegral.smul_integral_comp_mul_right (f:=f) (a:=-Real.pi) (b:=Real.pi) s
  simp_rw [hcomp] at H
  have H' : (s:ℂ)*(∫ u in -Real.pi..Real.pi,psi q h n u*Complex.exp (-(((t:ℝ)-moment 1 q h n):ℝ)*(u:ℂ)*Complex.I)) =
      ∫ v:ℝ,fullPsi q h n v*oscillate w v := by
    rw [←Complex.real_smul]
    rw [H,neg_mul,intervalIntegral.integral_of_le (by nlinarith [mul_nonneg Real.pi_pos.le hs.le] : -(Real.pi*s)≤Real.pi*s),←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae; apply Eventually.of_forall; intro v
    change (Icc (-(Real.pi*s)) (Real.pi*s)).indicator f v=(Icc (-(Real.pi*s)) (Real.pi*s)).indicator (scaledPsi q h n) v*oscillate w v
    by_cases hv:v∈Icc (-(Real.pi*s)) (Real.pi*s) <;> simp [hv,f]
  push_cast
  rw [centered_inversion prior hq.le hn.le]
  change (s:ℂ)*((1/(2*Real.pi):ℝ)*(∫ u in -Real.pi..Real.pi,psi q h n u*Complex.exp (-(((t:ℝ)-moment 1 q h n):ℝ)*(u:ℂ)*Complex.I))) = _
  rw [mul_left_comm,H']
  push_cast <;> rfl

lemma local_error_bound (inv:ProductInversionPrior) (gauss:GaussianTransformPrior)
    {q:ℝ} (hq:0<q) {h n:ℕ} (hn:h<n) (t:ℤ) :
    |sigma q h n*totalPMF q h n t-normalDensity (((t:ℝ)-moment 1 q h n)/sigma q h n)| ≤
      (1/(2*Real.pi))*l1Error q h n := by
  let w:=((t:ℝ)-moment 1 q h n)/sigma q h n
  have hp:0<(2:ℝ)*Real.pi:=by positivity
  have hpC:(2*Real.pi:ℂ)≠0:=by exact_mod_cast hp.ne'
  have HG:=gauss w
  have Hscaled:=scaled_inversion inv hq hn t
  have HD : (normalDensity w:ℂ)=(1/(2*Real.pi):ℝ)*(∫ v:ℝ,gaussChar v*oscillate w v) := by
    rw [HG]; push_cast; field_simp [hpC]
  have Hfull:=mul_osc_integrable (fullPsi_integrable q h n) w
  have Hg:=mul_osc_integrable gauss_integrable w
  have Hnorm : ‖(∫ v:ℝ, (fullPsi q h n v-gaussChar v)*oscillate w v)‖≤l1Error q h n := by
    have H:=norm_integral_le_integral_norm (μ:=volume) (fun v:ℝ=>(fullPsi q h n v-gaussChar v)*oscillate w v)
    simp_rw [norm_mul,oscillate_norm,mul_one] at H
    exact H
  have Hdiff : (∫ v:ℝ,fullPsi q h n v*oscillate w v)-(∫ v:ℝ,gaussChar v*oscillate w v)=
      ∫ v:ℝ,(fullPsi q h n v-gaussChar v)*oscillate w v := by rw [←integral_sub Hfull Hg]; simp_rw [sub_mul]
  have H : ‖((sigma q h n*totalPMF q h n t:ℝ):ℂ)-(normalDensity w:ℂ)‖ ≤ (1/(2*Real.pi))*l1Error q h n := by
    rw [Hscaled,HD,←mul_sub,Hdiff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left Hnorm (by positivity)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  exact H

-- Exact uniform local limit theorem: a single nonnegative error sequence
-- tending to zero bounds all integer targets t simultaneously.
theorem uniform_local_limit (inv:ProductInversionPrior) (gauss:GaussianTransformPrior)
    {q:ℕ→ℝ} {n:ℕ→ℕ} (h:ℕ) (hq:∀ᶠ i in atTop,0<q i)
    (hn:Tendsto n atTop atTop) (hm:Tendsto (fun i=>moment 1 (q i) 0 (n i)) atTop atTop) :
    ∃ E:ℕ→ℝ, (∀ i,0≤E i) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ i in atTop,∀ t:ℤ, |sigma (q i) h (n i)*totalPMF (q i) h (n i) t-
        normalDensity (((t:ℝ)-moment 1 (q i) h (n i))/sigma (q i) h (n i))|≤E i := by
  refine ⟨fun i=>(1/(2*Real.pi))*l1Error (q i) h (n i),fun i=>mul_nonneg (by positivity) (l1Error_nonneg ..),?_,?_⟩
  · simpa using (l1_error_limit h hq hn hm).const_mul (1/(2*Real.pi))
  · filter_upwards [hq,(tendsto_atTop.1 hn) (h+1)] with i hi hni
    intro t; exact local_error_bound inv gauss hi (by omega) t
end Lauritzen
