import TentLaw
import Quantile
open MeasureTheory ProbabilityTheory Set
namespace Tent
lemma Q_le {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) (u x : ℝ) :
    Q e u ≤ x ↔ u ≤ F e x := by
  have A : 0 < 1+e := by linarith
  have B : 0 < 1-e := by linarith
  unfold F
  rw [le_max_iff,le_div_iff₀ A,le_div_iff₀ B]
  rcases le_total u (1/2) with h|h
  · rw [left h]; constructor
    · intro H; left; linarith
    · rintro (H|H) <;> nlinarith
  · rw [right h]; constructor
    · intro H; right; linarith
    · rintro (H|H) <;> nlinarith
lemma Q_strict {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) : StrictMono (Q e) := by
  intro x y h
  apply lt_of_not_ge
  rw [Q_le he hs, inv he hs]
  exact h.not_ge
lemma cdf_tent {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) (x : ℝ) :
    cdf (tentLaw e) x = max 0 (min 1 (F e x)) := by
  let r := max 0 (min 1 (F e x))
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have h : Q e ⁻¹' Iic x =ᵐ[SP.U] Iic r := by
    filter_upwards [SP.U_ae] with u hu
    apply propext
    change Q e u ≤ x ↔ u ≤ max 0 (min 1 (F e x))
    rw [Q_le he hs,le_max_iff,le_min_iff]
    simp [hu.1.not_ge,hu.2.le]
  letI : IsProbabilityMeasure (tentLaw e) := by
    change IsProbabilityMeasure (SP.U.map (Q e))
    exact Measure.isProbabilityMeasure_map (q_meas e).aemeasurable
  rw [cdf_eq_real,Measure.real]
  change ((SP.U.map (Q e)) (Iic x)).toReal = r
  rw [Measure.map_apply (q_meas e) measurableSet_Iic,measure_congr h,
    SP.U_Iic hr,ENNReal.toReal_ofReal hr.1]
lemma tent_cont {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) :
    Continuous (fun x => cdf (tentLaw e) x) := by
  simp_rw [cdf_tent he hs]
  unfold F
  fun_prop
end Tent
