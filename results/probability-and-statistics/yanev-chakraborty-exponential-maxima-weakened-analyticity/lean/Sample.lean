import Pdf
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory Set Filter
open scoped ENNReal Interval
noncomputable section
namespace Maxima

def maximum : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, x => max (maximum n (Fin.init x)) (x (Fin.last n))

def translated (m : ℕ) : (r : ℕ) → (Fin (m+r) → ℝ) → ℝ
  | 0, x => maximum m x
  | r+1, x => translated m r (Fin.init x) + x (Fin.last (m+r))/((m+r+1:ℕ):ℝ)

def sampleLaw (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => law f)

def statCDF {n : ℕ} (f : ℝ → ℝ) (stat : (Fin n → ℝ) → ℝ) (z : ℝ) : ℝ :=
  (sampleLaw f n).real (stat ⁻¹' Iic z)

def DistributionIdentity (f : ℝ → ℝ) (m r : ℕ) : Prop :=
  Measure.map (translated m r) (sampleLaw f (m+r)) =
  Measure.map (maximum (m+r)) (sampleLaw f (m+r))

theorem init_cont (n : ℕ) : Continuous (Fin.init : (Fin (n+1)→ℝ)→(Fin n→ℝ)) :=
  continuous_pi (fun i=>continuous_apply i.castSucc)

theorem maximum_cont (n : ℕ) : Continuous (maximum n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (ih.comp (init_cont n)).max (continuous_apply (Fin.last n))

theorem translated_cont (m r : ℕ) : Continuous (translated m r) := by
  induction r with
  | zero => exact maximum_cont m
  | succ r ih =>
    exact (ih.comp (init_cont (m+r))).add ((continuous_apply (Fin.last (m+r))).div_const _)

theorem maximum_le {n : ℕ} {x : Fin n→ℝ} {z : ℝ} (hz : 0 ≤ z) :
    maximum n x ≤ z ↔ ∀ i, x i ≤ z := by
  induction n with
  | zero => simp [maximum,hz]
  | succ n ih =>
    rw [maximum,max_le_iff,ih]
    constructor
    · intro h i
      refine Fin.lastCases h.2 (fun j => h.1 j) i
    · intro h
      exact ⟨fun i=>h i.castSucc,h (Fin.last n)⟩

theorem maximum_nonneg {n : ℕ} (x : Fin n→ℝ) : 0 ≤ maximum n x := by
  induction n with
  | zero => simp [maximum]
  | succ n ih => exact (ih (Fin.init x)).trans (le_max_left _ _)

theorem translated_nonneg (m r : ℕ) {x : Fin (m+r)→ℝ} (hx : ∀ i,0≤x i) :
    0 ≤ translated m r x := by
  induction r with
  | zero => exact maximum_nonneg x
  | succ r ih =>
    exact add_nonneg (ih (fun i => hx i.castSucc)) (div_nonneg (hx (Fin.last (m+r))) (Nat.cast_nonneg _))

theorem sample_prob {f : ℝ → ℝ} (hf : Pdf f) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw f n) := by
  letI : IsProbabilityMeasure (law f) := law_prob hf
  unfold sampleLaw
  infer_instance

theorem sample_nonneg {f : ℝ → ℝ} (hf : Pdf f) (n : ℕ) :
    ∀ᵐ x ∂sampleLaw f n, ∀ i, 0 ≤ x i := by
  letI : IsProbabilityMeasure (law f) := law_prob hf
  letI : IsProbabilityMeasure (sampleLaw f n) := sample_prob hf n
  let S : Set (Fin n→ℝ) := Set.univ.pi (fun _=>Ici (0:ℝ))
  have hs : MeasurableSet S := MeasurableSet.univ_pi (fun _=>measurableSet_Ici)
  have hmass : sampleLaw f n S=1 := by
    unfold sampleLaw S
    rw [Measure.pi_pi]
    simp [law_Ici hf]
  have hae : ∀ᵐ x ∂sampleLaw f n, x∈S := by
    rw [ae_iff]
    change sampleLaw f n Sᶜ=0
    rw [measure_compl hs (by simp [hmass]),hmass,measure_univ,tsub_self]
  filter_upwards [hae] with x hx i
  exact hx i (mem_univ i)

theorem cdf_nonpositive {f : ℝ → ℝ} (hf : Pdf f) (m r : ℕ) {z : ℝ} (hz : z < 0) :
    statCDF f (translated m r) z=0 := by
  have he : ∀ᵐ x ∂sampleLaw f (m+r), x ∉ translated m r ⁻¹' Iic z := by
    filter_upwards [sample_nonneg hf (m+r)] with x hx
    exact fun hh => (not_le_of_gt hz) ((translated_nonneg m r hx).trans hh)
  have h0 := ae_iff.mp he
  rw [show {a | ¬ a ∉ translated m r ⁻¹' Iic z} = translated m r ⁻¹' Iic z by ext x; simp] at h0
  rw [statCDF,measureReal_def]
  rw [h0,ENNReal.toReal_zero]

theorem max_cdf {f : ℝ → ℝ} (hf : Pdf f) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    statCDF f (maximum n) z = (H f z)^n := by
  letI : IsProbabilityMeasure (law f) := law_prob hf
  have hs : maximum n ⁻¹' Iic z = Set.univ.pi (fun _ : Fin n=>Iic z) := by
    ext x; simp [maximum_le hz,Pi.le_def]
  rw [statCDF,measureReal_def,hs,sampleLaw,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_pow]
  exact congrArg (fun x : ℝ=>x^n) (law_cdf hf hz)

theorem cdf_congr {f : ℝ → ℝ} {m r : ℕ} (h : DistributionIdentity f m r) (z : ℝ) :
    statCDF f (translated m r) z = statCDF f (maximum (m+r)) z := by
  have h1 := congrArg (fun μ : Measure ℝ => μ (Iic z)) h
  rw [Measure.map_apply (translated_cont m r).measurable measurableSet_Iic,
      Measure.map_apply (maximum_cont (m+r)).measurable measurableSet_Iic] at h1
  exact congrArg ENNReal.toReal h1

end Maxima
