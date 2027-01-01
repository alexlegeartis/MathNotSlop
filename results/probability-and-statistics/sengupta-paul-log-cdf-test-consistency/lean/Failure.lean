import TentFailure
import TentCDF
import Witness
import RejectLaw
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section
lemma tent_prob (e : ℝ) : IsProbabilityMeasure (Tent.tentLaw e) := by
  change IsProbabilityMeasure (U.map (Tent.Q e))
  exact Measure.isProbabilityMeasure_map (Tent.q_meas e).aemeasurable
lemma tent_cdf_inv {e u : ℝ} (he : 0 < e) (hs : e ≤ 1/2) (hu : u∈Ioo (0:ℝ) 1) :
    cdf (Tent.tentLaw e) (Tent.Q e u) = u := by
  rw [Tent.cdf_tent he hs,Tent.inv he hs,min_eq_right hu.2.le,max_eq_right hu.1.le]
lemma tent_bad {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) : badCDF (Tent.tentLaw e) := by
  obtain ⟨a,b,ha,ha',hb,hb',hmid,h⟩ := Tent.kink he hs
  have H := Tent.Q_strict he hs
  have H1 := H ha'
  have H2 := H hb
  have U1 : a∈Ioo (0:ℝ) 1 := ⟨ha,by linarith⟩
  have U2 : (1/2:ℝ)∈Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have U3 : b∈Ioo (0:ℝ) 1 := ⟨by linarith,hb'⟩
  refine ⟨Tent.Q e a,Tent.Q e (1/2),Tent.Q e b,H1,H2,?_ ,?_⟩
  · rw [tent_cdf_inv he hs U1]; exact ha
  · have Ht : (Tent.Q e (1/2)-Tent.Q e a)/(Tent.Q e b-Tent.Q e a) = (1/2:ℝ) :=
      (div_eq_iff (sub_ne_zero.mpr (ne_of_gt (H1.trans H2)))).2 (by linarith)
    rw [Ht,tent_cdf_inv he hs U1,tent_cdf_inv he hs U2,tent_cdf_inv he hs U3]
    simp only [Tent.inv he hs] at h
    linarith

lemma failure_result (hS : SpacingInput) {w : ℕ→ℕ→ℝ} {α : ℝ} {c : ℕ→ℝ} {m M : ℝ}
    (hc : CutValid w α c) (ha : 0 < α) (hs : α < 1) (hm : 0 < m) (hM : 0 ≤ M)
    (hw : ∀ n j, 1 < j → j < n → m ≤ w n j ∧ w n j ≤ M) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧ P (Icc 0 1)ᶜ = 0 ∧
      Continuous (cdf P) ∧ badCDF P ∧ ∃ b : ℝ≥0∞, b < 1 ∧ ∀ᶠ n in atTop, rejection P w c n ≤ b := by
  obtain ⟨e,he,hes,b,hb,hfail⟩ := tent_failure hS hc ha hs hm hM hw
  let P := Tent.tentLaw e
  letI : IsProbabilityMeasure P := tent_prob e
  refine ⟨P,inferInstance,Tent.tent_ac he hes,Tent.tent_compact he hes,Tent.tent_cont he hes,tent_bad he hes,b,hb,?_⟩
  filter_upwards [hfail] with n hn
  change Cut.tail (orderLaw P n) (sampleTest n (w n)) (c n) ≤ b
  rw [← D_tail hS (Tent.Q e) (Tent.q_meas e) ((Tent.Q_strict he hes).monotone.monotoneOn (Ioo 0 1)) P rfl w n (c n)]
  exact hn

end
end SP
