import Cutoff
import Atoms
import Witness
import RejectLaw
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section
theorem atom_zero (n : ℕ) (w : ℕ→ℝ) : ∀ᵐ v ∂orderLaw atoms n, sampleTest n w v = 0 := by
  have H : ∀ᵐ v ∂iid atoms n, ∀ i, v i = 1 ∨ v i = 2 := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin n => atoms) i).quasiMeasurePreserving.ae atoms_support
  have K : ∀ᵐ v ∂iid atoms n, sampleTest n w (sorted v) = 0 := by
    filter_upwards [H] with v hv
    apply two_nodes n _ _ (a:=1) (b:=2)
    intro i hi hin
    rw [ext,dif_pos ⟨hi,hin⟩]
    exact hv (Tuple.sort v ⟨i-1,by omega⟩)
  exact (ae_map_iff (sorted_meas n).aemeasurable (measurableSet_eq_fun (sampleTest_meas n w) measurable_const)).2 K

lemma atoms_bad : badCDF atoms := by
  refine ⟨1,3/2,2,by norm_num,by norm_num,?_ ,?_⟩
  · rw [atoms_half _ le_rfl (by norm_num)]; norm_num
  · have H := atoms_kink
    norm_num at H ⊢
    linarith
theorem atoms_failure {w : ℕ→ℕ→ℝ} {α : ℝ} {c : ℕ→ℝ}
    (hc : CutValid w α c) (ha : 0 < α) (hs : α < 1) :
    badCDF atoms ∧ ∀ n ≥ 3, rejection atoms w c n = 0 := by
  refine ⟨atoms_bad,?_⟩
  intro n hn
  have hp := cutoff_nonneg hc ha hs hn
  unfold rejection Cut.tail
  have H : {v : Fin n→ℝ | c n < sampleTest n (w n) v} =ᵐ[orderLaw atoms n] (∅ : Set (Fin n→ℝ)) := by
    filter_upwards [atom_zero n (w n)] with v hv
    apply propext
    change c n < sampleTest n (w n) v ↔ False
    simp [hv,not_lt_of_ge hp]
  rw [measure_congr H,measure_empty]
end
end SP
