import RepAtom
import PhaseCDF
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

theorem cis_exp (z:ℂ) : Complex.exp z=(Real.exp z.re:ℂ)*cis z.im := by
  rw [Complex.exp_eq_exp_re_mul_sin_add_cos,cis,Complex.exp_mul_I]
  rw [Complex.ofReal_exp]

theorem arg_polar (z:ℂ) : z=(‖z‖:ℂ)*cis (Complex.arg z) := (Complex.norm_mul_exp_arg_mul_I z).symm

theorem phase_identity {a:ℂ→ℂ} {μ:Measure ℝ} (h:LogRep a μ) (n:ℕ) (t:ℝ) :
  a (w n t)=(‖a (w n t)‖:ℂ)*cis (θn μ (deriv a 0) n t) := by
  letI : IsProbabilityMeasure μ := h.1
  let z:=w n t
  let c:=deriv a 0
  let I:=∫ s,Complex.log (kernel z s) ∂μ
  have hz : z∈disk := w_disk n t
  have hi := kernel_log_integrable h.2.1 hz
  have HE := integral_im hi
  change (∫ s,Complex.im (Complex.log (kernel z s)) ∂μ)=I.im at HE
  simp only [Complex.log_im] at HE
  have hθ : θn μ c n t=Complex.arg c+t+(-I).im := by unfold θn; rw [Complex.neg_im,←HE]; ring
  have H := h.2.2.1 z hz
  change a z=c*z*Complex.exp (-I) at H
  have hc := arg_polar c
  have he : c*z*Complex.exp (-I) = ((‖c‖*r n*Real.exp (-I).re:ℝ):ℂ)*cis (θn μ c n t) := by
    rw [hθ,cis_add,cis_add,cis_exp (-I)]
    nth_rw 1 [hc]
    dsimp [z,w]
    push_cast
    ring
  rw [he] at H
  have hnorm := congrArg norm H
  have hpos : 0≤‖c‖*r n*Real.exp (-I).re := mul_nonneg (mul_nonneg (norm_nonneg _) (r_pos n).le) (Real.exp_pos _).le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos,cis_norm,mul_one] at hnorm
  rw [←hnorm] at H
  exact H

theorem phase_boundary_limit {a:ℂ→ℂ} {μ:Measure ℝ} (h:LogRep a μ) (ha:NullSingletonClass μ)
    {t:ℝ} (ht:t∈angles) (hn:Tendsto (fun n=>‖a (w n t)‖) atTop (𝓝 1)) :
    Tendsto (fun n=>a (w n t)) atTop (𝓝 (cis (θ μ (deriv a 0) t))) := by
  letI : IsProbabilityMeasure μ := h.1
  letI : NullSingletonClass μ := ha
  have hθ := (cis_cont.continuousAt.tendsto.comp (θn_lim h.2.1 (deriv a 0) ht))
  have H := hn.ofReal.mul hθ
  rw [Complex.ofReal_one,one_mul] at H
  exact H.congr' (Eventually.of_forall (fun n=>(phase_identity h n t).symm))

end
end WAT
