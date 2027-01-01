import MeasureBase
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
open MeasureTheory Set Filter
namespace JacobiQuad
noncomputable section

def cDens (A B : ℝ) (x : ℝ) : ℂ :=
  (x:ℂ)^((A:ℂ)-1)*(1-(x:ℂ))^((B:ℂ)-1)
lemma cDens_eq (A B : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    cDens A B x = (dens A B x:ℂ) := by
  unfold cDens dens
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

lemma beta_density_integrable {A B : ℝ} (ha : 0<A) (hb : 0<B) :
    Integrable (dens A B) vol01 := by
  have H := Complex.betaIntegral_convergent (u:=(A:ℂ)) (v:=(B:ℂ)) (by simpa) (by simpa)
  have HI : Integrable (cDens A B) vol01 := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp H
  apply HI.re.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)] with x hx
  change (cDens A B x).re = dens A B x
  rw [cDens_eq A B hx,Complex.ofReal_re]

lemma mass_density (A B : ℝ) : mass A B = ∫ x,dens A B x ∂vol01 := by
  unfold mass mu
  rw [integral_withDensity_eq_integral_toReal_smul (dens_meas A B).ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)] with x hx
  rw [ENNReal.toReal_ofReal (dens_pos A B hx).le,smul_eq_mul,mul_one]

lemma mass_gamma {A B : ℝ} (ha : 0<A) (hb : 0<B) :
    mass A B = Real.Gamma A * Real.Gamma B / Real.Gamma (A+B) := by
  have E : Complex.betaIntegral (A:ℂ) (B:ℂ) = (mass A B:ℂ) := by
    unfold Complex.betaIntegral
    rw [mass_density,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact cDens_eq A B hx
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),← Complex.ofReal_add,
    Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,← Complex.ofReal_mul,← Complex.ofReal_div] at E
  exact (Complex.ofReal_injective E).symm

lemma moment_shift (A B : ℝ) (k : ℕ) :
    (∫ x : ℝ, x^k ∂mu A B) = mass (A+(k:ℝ)) B := by
  rw [mass_density]
  unfold mu
  rw [integral_withDensity_eq_integral_toReal_smul (dens_meas A B).ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)] with x hx
  rw [ENNReal.toReal_ofReal (dens_pos A B hx).le,smul_eq_mul]
  unfold dens
  rw [show A+(k:ℝ)-1=A-1+(k:ℝ) by ring,Real.rpow_add hx.1,Real.rpow_natCast]
  ring

lemma mass_succ {A B : ℝ} (ha : 0<A) (hb : 0<B) :
    mass (A+1) B=A/(A+B)*mass A B := by
  rw [mass_gamma (by linarith : 0<A+1) hb,mass_gamma ha hb,
    show A+1+B=A+B+1 by ring,Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (show A+B≠0 by linarith)]
  have hG := (Real.Gamma_pos_of_pos (show 0<A+B by linarith)).ne'
  field_simp
  <;> ring

/-- All Euler beta inputs are now derived in the kernel from Mathlib's
complex beta integral and gamma recurrence. -/
theorem beta_facts : BetaFacts := by
  constructor
  · intro A B ha hb
    exact beta_density_integrable ha hb
  · intro A B ha hb
    rw [mass_gamma ha hb]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)) (Real.Gamma_pos_of_pos (by linarith))
  · intro A B ha hb
    have H := moment_shift A B 1
    norm_num at H
    rw [H,mass_succ ha hb]
  · intro A B ha hb
    have H := moment_shift A B 2
    norm_num at H
    rw [H,show A+2=A+1+1 by ring,mass_succ (by linarith : 0<A+1) hb,mass_succ ha hb]
    have hS : A+B≠0 := by linarith
    have hS' : A+B+1≠0 := by linarith
    field_simp
    <;> ring
end
end JacobiQuad
