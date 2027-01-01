import Base
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter Complex
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
def phi (a w:ℂ) : ℂ := (a-w)/(1-conj a*w)
lemma phi_denom {a w:ℂ} (ha:a∈D) (hw:w∈D) : 1-conj a*w≠0 := by
  intro H
  have E := congrArg norm (sub_eq_zero.mp H)
  rw [norm_one,norm_mul,Complex.norm_conj] at E
  have h1 := (mem_D _).mp ha
  have h2 := (mem_D _).mp hw
  nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr h2.le)]
lemma phi_gap (a w:ℂ) : ‖1-conj a*w‖^2-‖a-w‖^2=(1-‖a‖^2)*(1-‖w‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
lemma phi_mem {a w:ℂ} (ha:a∈D) (hw:w∈D) : phi a w∈D := by
  rw [mem_D,phi,norm_div,div_lt_one (norm_pos_iff.mpr (phi_denom ha hw))]
  have h1 := (mem_D _).mp ha
  have h2 := (mem_D _).mp hw
  have H := phi_gap a w
  have P : 0<(1-‖a‖^2)*(1-‖w‖^2) := mul_pos
    (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg w])
  nlinarith [norm_nonneg (a-w), norm_nonneg (1-conj a*w)]
lemma phi_analytic {a w:ℂ} (ha:a∈D) (hw:w∈D) : AnalyticAt ℂ (phi a) w := by
  have hu : AnalyticAt ℂ (fun z:ℂ=>a-z) w := analyticAt_const.sub analyticAt_id
  have hv : AnalyticAt ℂ (fun z:ℂ=>1-conj a*z) w := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact hu.div hv (phi_denom ha hw)
@[simp] lemma phi_zero (a:ℂ) : phi a 0=a := by simp [phi]
lemma phi_deriv (a:ℂ) : HasDerivAt (phi a) (a*conj a-1) 0 := by
  have hu : HasDerivAt (fun w:ℂ=>a-w) (-1) 0 := by
    simpa [Pi.sub_def,id] using! (hasDerivAt_const (0:ℂ) a).sub (hasDerivAt_id (0:ℂ))
  have hv : HasDerivAt (fun w:ℂ=>1-conj a*w) (-conj a) 0 := by
    simpa [Pi.sub_def,Pi.mul_def,id] using! (hasDerivAt_const (0:ℂ) (1:ℂ)).sub ((hasDerivAt_id (0:ℂ)).const_mul (conj a))
  have H := hu.div hv (by simp)
  convert! H using 1 <;> try rfl
  all_goals simp [phi,Pi.div_apply] <;> ring
lemma phi_deriv_norm {a:ℂ} (ha:a∈D) : ‖deriv (phi a) 0‖ = 1-‖a‖^2 := by
  rw [(phi_deriv a).deriv,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonpos (by nlinarith [(mem_D a).mp ha,norm_nonneg a]) |>.trans (by ring)
def composed (f:HInf) (a:Disk) : ℂ→ℂ := hfExt f ∘ phi a.val
lemma composed_analytic (f:HInf) (a:Disk) : AnalyticOnNhd ℂ (composed f a) D := by
  intro w hw
  exact (hf_analytic f _ (phi_mem a.property hw)).comp (phi_analytic a.property hw)
end Stroethoff
