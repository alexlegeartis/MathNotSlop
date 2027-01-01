import CrossMeasure
open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Set Finset
namespace MS
noncomputable section
variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n))

instance crossLawFinite : IsFiniteMeasure (crossLaw b) where
  measure_univ_lt_top := by
    unfold crossLaw
    rw [Measure.finsetSum_apply]
    simp [Measure.smul_apply,Measure.add_apply]
    exact ENNReal.mul_lt_top (by simp) (by simp)
lemma crossLaw_iso : IsoMeasure (crossLaw b) := by
  intro x
  rw [cross_integral b _ (fun u=>by change (inner ℝ x (-(u:E n)))^2=_; rw [inner_neg_right,neg_sq])]
  exact b.sum_sq_inner_left x
lemma crossLaw_even : EvenMeasure (crossLaw b) := by
  unfold EvenMeasure crossLaw
  have hm := (negUnit_continuous n).measurable
  rw [Measure.map_finset_sum' hm.aemeasurable]
  apply sum_congr rfl; intro i hi
  rw [Measure.map_smul,Measure.map_add _ _ hm,Measure.map_dirac' hm,Measure.map_dirac' hm,negUnit_neg,add_comm]
lemma crossLaw_power (j : ℕ) (x : E n) : aPower (crossLaw b) j x=basisPower b j x := by
  unfold aPower basisPower
  rw [cross_integral b _ (fun u=>by change (inner ℝ x (-(u:E n)))^(2*j)=_; rw [inner_neg_right,pow_mul,neg_sq,pow_mul])]
  rfl
end
end MS
