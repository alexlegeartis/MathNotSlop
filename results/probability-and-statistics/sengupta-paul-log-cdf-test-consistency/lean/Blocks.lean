import Arrival
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SP
noncomputable section

def coordSigma (S : Set ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun ω : Ω => ω i) (inferInstance : MeasurableSpace ℝ)
lemma coord_meas (S : Set ℕ) {i : ℕ} (hi : i ∈ S) :
    @Measurable Ω ℝ (coordSigma S) _ (fun ω => ω i) :=
  Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
lemma sigma_le (S : Set ℕ) : coordSigma S ≤ (inferInstance : MeasurableSpace Ω) := by
  apply iSup_le; intro i; apply iSup_le; intro hi
  exact (eval_meas i).comap_le
lemma block_indep (N : ℕ) :
    Indep (coordSigma (Iio N)) (coordSigma (Ici N)) μ := by
  exact indep_iSup_of_disjoint (fun i => (eval_meas i).comap_le) eval_ind.iIndep
    (Set.disjoint_left.mpr fun i hi hj => not_lt_of_ge (show N ≤ i from hj) (show i < N from hi))
lemma tail_coord (N : ℕ) : @Measurable Ω Ω (coordSigma (Ici N)) _ (fun ω i => ω (N+i)) :=
  by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le; intro i
    rw [MeasurableSpace.comap_comp]
    exact (coord_meas (Ici N) (i := N+i) (by simp)).comap_le

def prefixEvent (N : ℕ) (a b : ℕ→ℝ) : Set Ω := {ω | ∀ i < N, ω i ∈ Ioc (a i) (b i)}
lemma prefix_eq (N : ℕ) (a b : ℕ→ℝ) :
    prefixEvent N a b = ⋂ i ∈ Finset.range N, (fun ω : Ω => ω i) ⁻¹' Ioc (a i) (b i) := by
  ext ω; simp [prefixEvent]
lemma prefix_meas (N : ℕ) (a b : ℕ→ℝ) :
    MeasurableSet[coordSigma (Iio N)] (prefixEvent N a b) := by
  rw [prefix_eq]
  apply MeasurableSet.biInter (Finset.range N).countable_toSet
  intro i hi
  exact coord_meas (Iio N) (Finset.mem_range.mp hi) measurableSet_Ioc
lemma prefix_prob (N : ℕ) (a b : ℕ→ℝ) (ha : ∀ i < N, 0 ≤ a i) (hb : ∀ i < N, a i < b i) :
    0 < μ (prefixEvent N a b) := by
  rw [prefix_eq, eval_ind.meas_biInter]
  · simp_rw [eval_Ioc]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => (ν_Ioc_pos (ha i (Finset.mem_range.mp hi)) (hb i (Finset.mem_range.mp hi))).ne')
  · intro i hi
    exact (show @Measurable Ω ℝ (MeasurableSpace.comap (fun ω : Ω => ω i) _) _ (fun ω => ω i) from Measurable.of_comap_le le_rfl) measurableSet_Ioc
lemma prefix_tail (N : ℕ) (a b : ℕ→ℝ) {S : Set Ω} (hs : MeasurableSet S) :
    μ (prefixEvent N a b ∩ (fun ω i => ω (N+i)) ⁻¹' S) =
      μ (prefixEvent N a b) * μ S := by
  have H := (Indep_iff _ _ _).mp (block_indep N) _ _ (prefix_meas N a b) ((tail_coord N) hs)
  rw [← Measure.map_apply (shift_meas N) hs, shift_law] at H
  exact H
end
end SP
