import Restrictions
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Classical
namespace BCD

def f (μ : Measure C) (x : C) : ℝ := (μ.rnDeriv σ x).toReal

theorem f_meas (μ : Measure C) : Measurable (f μ) :=
  ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv μ σ)

theorem f_nonneg (μ : Measure C) (x : C) : 0 ≤ f μ x := ENNReal.toReal_nonneg

theorem rn_map_reflect (b : C) (μ : Measure C) [IsFiniteMeasure μ] :
    (fun x => (μ.map (R b)).rnDeriv σ x) =ᵐ[σ] (fun x => μ.rnDeriv σ (R b x)) := by
  have h := (R_embedding b).rnDeriv_map μ σ
  rw [(R_preserving b).map_eq] at h
  filter_upwards [(R_preserving b).quasiMeasurePreserving.ae h] with x hx
  simp only [R_invol b x] at hx
  exact hx

-- Apply RN derivatives to the restricted equilibrium, then use uniqueness under reflection.
theorem density_pos (b : C) (p q : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ]
    (h : P b p q μ = μ) : ∀ᵐ x ∂σ, 0 < s b x →
      f μ x = (p:ℝ)*(f μ x + f μ (R b x)) := by
  let ν := μ.map (R b)
  letI : IsFiniteMeasure ν := μ.isFiniteMeasure_map (R b)
  let A := Hpos b
  have he : μ.restrict A = p • ((μ+ν).restrict A) := stationary_pos b p q μ h
  have h1 := Measure.rnDeriv_restrict μ σ (hp_meas b)
  have h2 := Measure.rnDeriv_restrict (μ+ν) σ (hp_meas b)
  have h3 := Measure.rnDeriv_smul_left ((μ+ν).restrict A) σ p
  have h4 := Measure.rnDeriv_add μ ν σ
  have h5 := rn_map_reflect b μ
  filter_upwards [h1,h2,h3,h4,h5,Measure.rnDeriv_ne_top μ σ,
    Measure.rnDeriv_ne_top ν σ] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hp
  have hx : x∈A := hp
  change (μ.restrict A).rnDeriv σ x = (Hpos b).indicator (μ.rnDeriv σ) x at hx1
  change ((μ+ν).restrict A).rnDeriv σ x = (Hpos b).indicator ((μ+ν).rnDeriv σ) x at hx2
  rw [Set.indicator_of_mem hx] at hx1 hx2
  have e : μ.rnDeriv σ x = (p:ℝ≥0∞) * (μ.rnDeriv σ x + ν.rnDeriv σ x) := by
    calc μ.rnDeriv σ x = (μ.restrict A).rnDeriv σ x := hx1.symm
      _ = (p • ((μ+ν).restrict A)).rnDeriv σ x := by rw [he]
      _ = (p:ℝ≥0∞) * ((μ+ν).restrict A).rnDeriv σ x := hx3
      _ = _ := by rw [hx2,hx4]; rfl
  have ee := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hx6 hx7,ENNReal.coe_toReal] at ee
  simpa [f,ν,hx5] using ee

theorem density_neg (b : C) (p q : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ]
    (h : P b p q μ = μ) : ∀ᵐ x ∂σ, s b x < 0 →
      f μ x = (q:ℝ)*(f μ x + f μ (R b x)) := by
  let ν := μ.map (R b)
  letI : IsFiniteMeasure ν := μ.isFiniteMeasure_map (R b)
  let A := Hneg b
  have he : μ.restrict A = q • ((μ+ν).restrict A) := stationary_neg b p q μ h
  have h1 := Measure.rnDeriv_restrict μ σ (hn_meas b)
  have h2 := Measure.rnDeriv_restrict (μ+ν) σ (hn_meas b)
  have h3 := Measure.rnDeriv_smul_left ((μ+ν).restrict A) σ q
  have h4 := Measure.rnDeriv_add μ ν σ
  have h5 := rn_map_reflect b μ
  filter_upwards [h1,h2,h3,h4,h5,Measure.rnDeriv_ne_top μ σ,
    Measure.rnDeriv_ne_top ν σ] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hp
  have hx : x∈A := hp
  change (μ.restrict A).rnDeriv σ x = (Hneg b).indicator (μ.rnDeriv σ) x at hx1
  change ((μ+ν).restrict A).rnDeriv σ x = (Hneg b).indicator ((μ+ν).rnDeriv σ) x at hx2
  rw [Set.indicator_of_mem hx] at hx1 hx2
  have e : μ.rnDeriv σ x = (q:ℝ≥0∞) * (μ.rnDeriv σ x + ν.rnDeriv σ x) := by
    calc μ.rnDeriv σ x = (μ.restrict A).rnDeriv σ x := hx1.symm
      _ = (q • ((μ+ν).restrict A)).rnDeriv σ x := by rw [he]
      _ = (q:ℝ≥0∞) * ((μ+ν).restrict A).rnDeriv σ x := hx3
      _ = _ := by rw [hx2,hx4]; rfl
  have ee := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hx6 hx7,ENNReal.coe_toReal] at ee
  simpa [f,ν,hx5] using ee

theorem density_balanced (b : C) (μ : Measure C) [IsFiniteMeasure μ]
    (h : P b (1/2) (1/2) μ = μ) :
    ∀ᵐ x ∂σ, f μ (R b x) = f μ x := by
  have h' := rn_map_reflect b μ
  rw [balanced_reflect b μ h] at h'
  filter_upwards [h'] with x hx
  exact congrArg ENNReal.toReal hx.symm
end BCD
