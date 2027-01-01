import Radon
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.Basic
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
namespace RV
noncomputable section
def linearO (q : O) : Plane ≃L[ℝ] Plane where
  toFun := act q
  invFun := act (trans q)
  left_inv := trans_act q
  right_inv := act_trans q
  map_add' := act_add q
  map_smul' := fun r x => act_scale q r x
  continuous_toFun := by unfold act dot; fun_prop
  continuous_invFun := by unfold act dot; fun_prop
lemma mean_invariant (q : O) (μ : Measure Plane) [IsAddHaarMeasure μ]
    (hp : μ B ≠ 0) (hf : μ B ≠ ⊤) : μ.map (act q) = μ := by
  let _ : IsAddHaarMeasure (μ.map (act q)) := (linearO q).isAddHaarMeasure_map μ
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0, μ.map (act q) = c • μ :=
    ⟨_,isAddLeftInvariant_eq_smul _ _⟩
  have E : (c : ℝ≥0∞) * μ B = 1 * μ B := by
    rw [one_mul, ← smul_eq_mul, ← ENNReal.smul_def, ← Measure.smul_apply, ← hc,
      map_apply (act_meas q) B_meas, act_preimage_B]
  rw [ENNReal.mul_left_inj hp hf,ENNReal.coe_eq_one] at E
  rwa [E,one_smul] at hc
end
end RV
