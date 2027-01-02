import TiltCDF
import Mixture
import MixtureEq
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable def U01 : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure U01 := ⟨by
  simp [U01,Measure.restrict_apply_univ,Real.volume_Ioc]⟩
/-- Khintchine representation of a mode-zero probability law, specialized to
bounded nonnegative support (Ion–Klaassen–van den Heuvel 2023, Lemma A.1).
The support bound on the scale follows by independence and support of U01. -/
def KhintchineInput : Prop :=
  ∀ (ν : Measure ℝ) (M : ℝ), IsProbabilityMeasure ν →
    (∀ᵐ r ∂ν, r∈Icc 0 M) →
    ConcaveOn ℝ (Ici 0) (fun s => ν.real (Iic s)) →
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
      (∀ᵐ r ∂η, r∈Icc 0 M) ∧
      Measure.map (fun v : ℝ×ℝ => v.1*v.2) (U01.prod η) = ν
lemma U01_moment (k : ℕ) : ∫ u, u^k ∂U01 = 1/(k+1:ℝ) := by
  unfold U01
  rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp
lemma law_moment {ν η : Measure ℝ} [IsProbabilityMeasure η]
    (he : Measure.map (fun v : ℝ×ℝ => v.1*v.2) (U01.prod η)=ν) (k : ℕ) :
    ∫ r, r^k ∂ν = (∫ r, r^k ∂η)/(k+1:ℝ) := by
  rw [← he,integral_map (by fun_prop : AEMeasurable (fun v:ℝ×ℝ=>v.1*v.2) (U01.prod η))
    (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_prod_mul (μ:=U01) (ν:=η) (fun u:ℝ=>u^k) (fun r:ℝ=>r^k),U01_moment]
  ring
lemma integrable_scale_pow {η : Measure ℝ} [IsProbabilityMeasure η] {M : ℝ}
    (hM : 0≤M) (hη : ∀ᵐ r ∂η, r∈Icc 0 M) (k : ℕ) : Integrable (fun r : ℝ=>r^k) η := by
  refine Integrable.of_bound (by fun_prop) (M^k) ?_
  filter_upwards [hη] with r hr
  rw [Real.norm_eq_abs,abs_pow,abs_of_nonneg hr.1]
  exact pow_le_pow_left₀ hr.1 hr.2 _
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω→ℝ} {M : ℝ}
lemma tilt_mix (kh : KhintchineInput) (hf : Full Y μ) (hn : μ ≠ 0) (hY : Measurable Y)
    (hM : 0≤M) (hbd : ∀ᵐ u ∂μ, Y u∈Icc 0 M)
    (hc : ConcaveOn ℝ (Ici 0) (cdf Y μ)) (t : ℝ) (ht : 0≤t) :
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
      (∀ᵐ r ∂η, r∈Icc 0 M) ∧
      (∀ k : ℕ, ∫ r, r^k ∂η = (k+1:ℝ)*rat Y μ k (-t)) ∧
      Measure.map (fun v:ℝ×ℝ=>v.1*v.2) (U01.prod η) = Measure.map Y (tilt Y μ (-t)) := by
  let ρ := tilt Y μ (-t)
  let ν := Measure.map Y ρ
  letI : IsProbabilityMeasure ρ := tilt_prob hf hn (-t)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hbd' : ∀ᵐ u ∂ρ, Y u∈Icc 0 M := (tilt_ac (Y:=Y) (μ:=μ) (-t)).ae_le hbd
  have hv : ∀ᵐ r∂ν, r∈Icc 0 M := by
    exact (ae_map_iff hY.aemeasurable measurableSet_Icc).2 hbd'
  have heq : (fun s => ν.real (Iic s)) = cdf Y ρ := by
    funext s
    unfold cdf Measure.real ν
    rw [Measure.map_apply hY measurableSet_Iic]
  have C : ConcaveOn ℝ (Ici 0) (fun s=>ν.real (Iic s)) := by
    rw [heq]; exact tilt_concave hf hn hY hc ht
  obtain ⟨η,hη,hB,E⟩ := kh ν M inferInstance hv C
  letI : IsProbabilityMeasure η := hη
  refine ⟨η,hη,hB,?_,E⟩
  intro k
  have H := law_moment E k
  change (∫ r, r^k ∂Measure.map Y ρ) = _ at H
  rw [integral_map hY.aemeasurable (by fun_prop),show ρ=tilt Y μ (-t) by rfl,tilt_moment] at H
  have H' := (eq_div_iff (show (k+1:ℝ)≠0 by positivity)).mp H
  linarith
lemma unimodal_skew (kh : KhintchineInput) (hf : Full Y μ) (hn : μ ≠ 0) (hY : Measurable Y)
    (hM : 0≤M) (hbd : ∀ᵐ u ∂μ, Y u∈Icc 0 M)
    (hc : ConcaveOn ℝ (Ici 0) (cdf Y μ)) (t : ℝ) (ht : 0≤t) :
    0 ≤ skew Y μ (-t) := by
  obtain ⟨η,hη,hB,H,_⟩ := tilt_mix kh hf hn hY hM hbd hc t ht
  letI : IsProbabilityMeasure η := hη
  have h0 : ∀ᵐ r ∂η, 0≤r := hB.mono fun r hr=>hr.1
  have h1 := integrable_scale_pow hM hB 1
  have h2 := integrable_scale_pow hM hB 2
  have h3 := integrable_scale_pow hM hB 3
  apply QiScalar.mixture_skew (fun r:ℝ=>r) h0 (by simpa using h1) h2 h3
    (by have E := H 1; norm_num at E; exact E)
    (by have E := H 2; norm_num at E; exact E)
    (by have E := H 3; norm_num at E; exact E)
end Qi
