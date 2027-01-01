import Distribution
import Truncation
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

/-- k is the zero-based index of the log series. -/
def betaTerm (k : ℕ) (t : ℝ) : ℝ :=
  (Ioc 0 1).indicator (fun t => (1-t)^(k+1)/(k+1)) t
def approxPdf (K : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range K, betaTerm k t

theorem beta_nonneg (k : ℕ) (t : ℝ) : 0 ≤ betaTerm k t := by
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · rw [betaTerm,indicator_of_mem ht]; exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity)
  · simp [betaTerm,ht]

theorem beta_integrable (k : ℕ) : Integrable (betaTerm k) volume := by
  unfold betaTerm
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
  exact (show Continuous (fun t : ℝ => (1-t)^(k+1)/((k:ℝ)+1)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem beta_meas (k : ℕ) : Measurable (betaTerm k) := by
  unfold betaTerm
  exact (show Continuous (fun t : ℝ => (1-t)^(k+1)/((k:ℝ)+1)) by fun_prop).measurable.indicator measurableSet_Ioc

theorem beta_mass (k : ℕ) : (∫ t, betaTerm k t) = 1/((k:ℝ)+1)/((k:ℝ)+2) := by
  unfold betaTerm
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(k+1)) 1]
  simp [integral_pow]
  ring

theorem beta_hasSum (t : ℝ) : HasSum (fun k => betaTerm k t) (pdf t) := by
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · have hh : |1-t| < 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hh
    simpa [betaTerm,pdf,ht,show 1-(1-t)=t by ring] using h
  · simpa [betaTerm,pdf,ht] using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)

theorem approx_nonneg (K : ℕ) (t : ℝ) : 0 ≤ approxPdf K t :=
  Finset.sum_nonneg fun k _ => beta_nonneg k t
theorem approx_le_pdf (K : ℕ) (t : ℝ) : approxPdf K t ≤ pdf t := by
  rw [← (beta_hasSum t).tsum_eq]
  exact (beta_hasSum t).summable.sum_le_tsum (Finset.range K) (fun i _ => beta_nonneg i t)

theorem approx_integrable (K : ℕ) : Integrable (approxPdf K) volume :=
  integrable_finset_sum _ (fun k _ => beta_integrable k)
theorem approx_meas (K : ℕ) : Measurable (approxPdf K) :=
  Finset.measurable_sum _ fun k _ => beta_meas k

theorem approx_mass (K : ℕ) : (∫ t, approxPdf K t) = (K:ℝ)/(K+1) := by
  unfold approxPdf
  rw [integral_finset_sum _ (fun k _ => beta_integrable k)]
  simp_rw [beta_mass]
  exact telescoping_trunc K

def prodApprox (s K : ℕ) (z : Fin s→ℝ) : ℝ := ∏ i, approxPdf K (z i)
def gApprox (s K : ℕ) (x : ℝ) : ℝ := ∫ z : Fin s→ℝ, if total s z < x then prodApprox s K z else 0

theorem prodApprox_nonneg (s K : ℕ) (z : Fin s→ℝ) : 0 ≤ prodApprox s K z :=
  Finset.prod_nonneg fun i _ => approx_nonneg K _
theorem prodApprox_le (s K : ℕ) (z : Fin s→ℝ) : prodApprox s K z ≤ prodPdf s z :=
  Finset.prod_le_prod (fun i _ => approx_nonneg K _) (fun i _ => approx_le_pdf K _)

theorem prodApprox_integrable (s K : ℕ) : Integrable (prodApprox s K) volume :=
  Integrable.fintype_prod (f := fun _ : Fin s => approxPdf K) (μ := fun _ => volume) (fun _ => approx_integrable K)
theorem prodApprox_meas (s K : ℕ) : Measurable (prodApprox s K) :=
  Finset.measurable_prod _ fun i _ => (approx_meas K).comp (measurable_pi_apply i)
theorem prodApprox_mass (s K : ℕ) : (∫ z, prodApprox s K z) = ((K:ℝ)/(K+1))^s := by
  unfold prodApprox
  rw [integral_fintype_prod_volume_eq_pow,approx_mass]
  simp

theorem approx_kernel_integrable (s K : ℕ) (x : ℝ) :
    Integrable (fun z => if total s z < x then prodApprox s K z else 0) volume := by
  apply (prodApprox_integrable s K).mono
  · exact (Measurable.ite (measurableSet_lt (total_cont s).measurable measurable_const)
      (prodApprox_meas s K) measurable_const).aestronglyMeasurable
  · filter_upwards with z
    split_ifs <;> simp

theorem approx_uniform (s K : ℕ) (x : ℝ) :
    0 ≤ g s x - gApprox s K x ∧
    g s x - gApprox s K x ≤ 1-((K:ℝ)/(K+1))^s ∧
    g s x - gApprox s K x ≤ (s:ℝ)/(K+1) := by
  have heq : g s x - gApprox s K x =
      ∫ z, (if total s z < x then prodPdf s z else 0) -
        (if total s z < x then prodApprox s K z else 0) := by
    exact (integral_sub (g_integrable_kernel s x) (approx_kernel_integrable s K x)).symm
  have hnon : 0 ≤ g s x - gApprox s K x := by
    rw [heq]
    apply integral_nonneg
    intro z; change 0 ≤ (if total s z < x then prodPdf s z else 0) -
        (if total s z < x then prodApprox s K z else 0)
    split_ifs <;> simp [sub_nonneg.mpr (prodApprox_le s K z)]
  have hbound : g s x - gApprox s K x ≤ 1-((K:ℝ)/(K+1))^s := by
    rw [heq]
    calc
      _ ≤ ∫ z, prodPdf s z - prodApprox s K z := by
        apply integral_mono ((g_integrable_kernel s x).sub (approx_kernel_integrable s K x))
          ((prodPdf_integrable s).sub (prodApprox_integrable s K))
        intro z
        change (if total s z < x then prodPdf s z else 0) -
            (if total s z < x then prodApprox s K z else 0) ≤ prodPdf s z - prodApprox s K z
        split_ifs <;> simp [sub_nonneg.mpr (prodApprox_le s K z)]
      _ = _ := by
        rw [integral_sub (prodPdf_integrable s) (prodApprox_integrable s K),prodPdf_mass,prodApprox_mass]
  exact ⟨hnon,hbound,hbound.trans (truncation_bound K s)⟩

end
end Strauch
