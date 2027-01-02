import Base
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace DG
theorem CF_real (μ : Measure ℝ) (t : ℝ) :
    CF μ (t:ℂ) = charFun μ t := by
  rw [CF,charFun_apply_real]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    congr 1
    push_cast
    ring

theorem CF_map_mul (μ : Measure ℝ) (b : ℝ) (z : ℂ) :
    CF (μ.map (fun x => b*x)) z = CF μ ((b:ℂ)*z) := by
  rw [CF,CF,integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    congr 1
    push_cast
    ring

theorem CF_add_prod (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (z : ℂ) :
    CF ((μ.prod ν).map (fun x : ℝ×ℝ => x.1+x.2)) z = CF μ z * CF ν z := by
  rw [CF,CF,CF,integral_map (by fun_prop) (by fun_prop),← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change Complex.exp (z*Complex.I*((x.1+x.2:ℝ):ℂ)) =
      Complex.exp (z*Complex.I*(x.1:ℂ))*Complex.exp (z*Complex.I*(x.2:ℂ))
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

def Additive (p q b : ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (law q 1).map (fun x => b*x) = ((law p 1).prod ν).map (fun x : ℝ×ℝ => x.1+x.2)

def ProductCF (p q b : ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    ∀ t : ℝ, charFun (law q 1) (b*t) = charFun (law p 1) t * charFun ν t

theorem additive_iff_product {p q b : ℝ} (hp : 0<p) (hq : 0<q) :
    Additive p q b ↔ ProductCF p q b := by
  letI : IsProbabilityMeasure (law p 1) := law_prob hp zero_lt_one
  letI : IsProbabilityMeasure (law q 1) := law_prob hq zero_lt_one
  constructor
  · rintro ⟨ν,hν,h⟩
    letI : IsProbabilityMeasure ν := hν
    refine ⟨ν,hν,fun t => ?_⟩
    have H := congrArg (fun μ => CF μ (t:ℂ)) h
    change CF ((law q 1).map (fun x => b*x)) (t:ℂ) =
      CF (((law p 1).prod ν).map (fun x : ℝ×ℝ => x.1+x.2)) (t:ℂ) at H
    rw [CF_map_mul,CF_add_prod,←Complex.ofReal_mul,CF_real,CF_real,CF_real] at H
    exact H
  · rintro ⟨ν,hν,h⟩
    letI : IsProbabilityMeasure ν := hν
    refine ⟨ν,hν,?_⟩
    apply Measure.ext_of_charFun
    funext t
    rw [←CF_real ((law q 1).map (fun x => b*x)) t,
      ←CF_real (((law p 1).prod ν).map (fun x : ℝ×ℝ => x.1+x.2)) t,
      CF_map_mul,CF_add_prod,←Complex.ofReal_mul,CF_real,CF_real,CF_real]
    exact h t

theorem necessary {p q b : ℝ} (hp : 0<p) (hq : 0<q) (h : Additive p q b) :
    (∀ t : ℝ, ‖F q 1 ((b*t:ℝ):ℂ) / (mass q 1:ℂ)‖ ≤ ‖F p 1 (t:ℂ) / (mass p 1:ℂ)‖) ∧
    (∀ z : ℂ, F p 1 z = 0 → F q 1 ((b:ℂ)*z) = 0) := by
  obtain ⟨ν,hν,he⟩ := h
  letI : IsProbabilityMeasure ν := hν
  letI : IsProbabilityMeasure (law p 1) := law_prob hp zero_lt_one
  letI : IsProbabilityMeasure (law q 1) := law_prob hq zero_lt_one
  have H (z : ℂ) : CF (law q 1) ((b:ℂ)*z) = CF (law p 1) z * CF ν z := by
    rw [← CF_map_mul,he,CF_add_prod]
  constructor
  · intro t
    have hh := H (t:ℂ)
    rw [←Complex.ofReal_mul,CF_real,CF_real,CF_real] at hh
    rw [←CF_law hq zero_lt_one,←CF_law hp zero_lt_one,CF_real,CF_real,hh,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one t)
  · intro z hz
    have hh := H z
    rw [CF_law hq zero_lt_one,CF_law hp zero_lt_one,hz,zero_div,zero_mul] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (Complex.ofReal_ne_zero.mpr (mass_pos hq zero_lt_one).ne')
end DG
