import Null
import WeightBase
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Cut
noncomputable section
lemma q_nonempty {A : Type*} [MeasurableSpace A] (m : Measure A) [IsProbabilityMeasure m]
    {Y : A → ℝ} (hY : Measurable Y) {α : ℝ} (ha : 0 < α) :
    ∃ b, tail m Y b ≤ ENNReal.ofReal α := by
  have H : Tendsto (fun n : ℕ => tail m Y n) atTop (𝓝 0) := by
    have H := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ:=m) atTop
      (A:=∅) (As := fun n : ℕ => {ω : A | (n:ℝ)<Y ω}) MeasurableSet.empty (fun n : ℕ => measurableSet_lt measurable_const hY)
      (by
        apply ae_of_all
        intro ω
        obtain ⟨N,hN⟩ := exists_nat_gt (Y ω)
        filter_upwards [eventually_ge_atTop N] with n hn
        have h : Y ω < n := hN.trans_le (by exact_mod_cast hn)
        change (n:ℝ)<Y ω ↔ ω∈(∅ : Set A)
        simp [not_lt_of_ge h.le])
    simpa [tail] using H
  obtain ⟨n,hn⟩ := (H.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ha))).exists
  exact ⟨n,hn.le⟩
lemma q_nonneg {A : Type*} [MeasurableSpace A] (m : Measure A) [IsProbabilityMeasure m]
    {Y : A → ℝ} (hY : Measurable Y) (hp : ∀ᵐ ω ∂m, 0 ≤ Y ω) {α : ℝ} (ha : 0 < α) (hs : α < 1) :
    0 ≤ qcut m Y α := by
  obtain ⟨b,hb⟩ := q_nonempty m hY ha
  apply le_csInf ⟨b,hb⟩
  intro a ha'
  by_contra! h
  have H : tail m Y a = 1 := by
    unfold tail
    have E : {ω | a < Y ω} =ᵐ[m] univ := hp.mono fun ω hw => propext (iff_of_true (h.trans_le hw) (mem_univ ω))
    rw [measure_congr E,measure_univ]
  change tail m Y a ≤ _ at ha'
  rw [H] at ha'
  exact (ENNReal.ofReal_lt_one.mpr hs).not_ge ha'
end
end Cut
namespace SP
noncomputable section
def sampleCut (p α : ℝ) (w : ℕ→ℕ→ℝ) (n : ℕ) :=
  Cut.qcut (orderLaw (nullLaw p) n) (sampleTest n (w n)) α
-- Theorem 4.1 of Sengupta–Paul, exact source cutoff definition.
def CutValid (w : ℕ→ℕ→ℝ) (α : ℝ) (c : ℕ→ℝ) : Prop :=
  ∀ n ≥ 3, Tendsto (fun p : ℝ => sampleCut p α w n) (𝓝[>] 0) (𝓝 (c n))

lemma cut_eq (hS : SpacingInput) {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (w : ℕ→ℕ→ℝ) (α : ℝ) (n : ℕ) :
    sampleCut p α w n = Cut.qcut μ (nullD p w n) α := by
  unfold sampleCut Cut.qcut nullD
  congr 1; ext a
  change Cut.tail (orderLaw (nullLaw p) n) (sampleTest n (w n)) a ≤ _ ↔ Cut.tail μ (D (nullQ p) w n) a ≤ _
  rw [D_tail hS _ (nullQ_meas p) (nullQ_mono hp) (nullLaw p) rfl]
lemma cutoff_lower (hS : SpacingInput) {w : ℕ→ℕ→ℝ} {α : ℝ} {c : ℕ→ℝ}
    (hc : CutValid w α c) (hα : 0 < α) {n : ℕ} (hn : 3 ≤ n) {a : ℝ}
    (h : ENNReal.ofReal α < Cut.tail μ (B w n) a) : a ≤ c n := by
  have H := (null_tail_limit w (show 0 < n by omega) a).eventually (lt_mem_nhds h)
  apply ge_of_tendsto (hc n hn)
  filter_upwards [H,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with p h₁ h₂ h₃
  rw [cut_eq hS ⟨h₂,h₃⟩]
  exact Cut.qlo μ (Cut.q_nonempty μ (D_meas (nullQ_meas p) w n) hα) h₁
lemma cutoff_upper (hS : SpacingInput) {w : ℕ→ℕ→ℝ} {α : ℝ} {c : ℕ→ℝ}
    (hc : CutValid w α c) (hα : α < 1) {n : ℕ} (hn : 3 ≤ n) {a : ℝ}
    (h : Cut.tail μ (B w n) a < ENNReal.ofReal α) : c n ≤ a := by
  have H := (null_tail_limit w (show 0 < n by omega) a).eventually (gt_mem_nhds h)
  apply le_of_tendsto (hc n hn)
  filter_upwards [H,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with p h₁ h₂ h₃
  rw [cut_eq hS ⟨h₂,h₃⟩]
  exact Cut.qhi μ (ae_of_all _ fun ω => test_nonneg ..) hα h₁.le
lemma cutoff_nonneg {w : ℕ→ℕ→ℝ} {α : ℝ} {c : ℕ→ℝ}
    (hc : CutValid w α c) (ha : 0 < α) (hs : α < 1) {n : ℕ} (hn : 3 ≤ n) : 0 ≤ c n := by
  apply ge_of_tendsto (hc n hn)
  exact Eventually.of_forall fun p => Cut.q_nonneg _ (sampleTest_meas n (w n)) (ae_of_all _ fun v => test_nonneg ..) ha hs

lemma cutoff_zero (hS : SpacingInput) {w : ℝ→ℝ} {α : ℝ} {c : ℕ→ℝ} {M : ℝ}
    (hc : CutValid (weightOf w) α c) (ha : 0 < α) (hs : α < 1) (hM : 0 ≤ M)
    (hw : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ w u ∧ w u ≤ M) (hcont : ContinuousAt w 0) (h0 : w 0 = 0) :
    Tendsto c atTop (𝓝 0) := by
  have H : ∀ᵐ ω ∂μ, Tendsto (fun n => B (weightOf w) n ω) atTop (𝓝 0) := by
    filter_upwards [law_slln,eval_pos] with ω hl hp
    exact weighted_zero (xarr_mono hp) (err_zero hp hl) hM hw hcont h0
  rw [Metric.tendsto_nhds]
  intro ε hε
  have Htail : Tendsto (fun n => Cut.tail μ (B (weightOf w) n) (ε/2)) atTop (𝓝 0) := by
    have J := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ:=μ) atTop (A:=∅)
      (As := fun n : ℕ => {ω : Ω | ε/2 < B (weightOf w) n ω}) MeasurableSet.empty (fun n => measurableSet_lt measurable_const (B_meas (weightOf w) n))
      (by
        filter_upwards [H] with ω hl
        filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with n hn
        change ε/2 < B (weightOf w) n ω ↔ ω∈(∅ : Set Ω)
        simp [not_lt_of_ge hn.le])
    simpa [Cut.tail] using J
  filter_upwards [Htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ha)), eventually_ge_atTop 3] with n hn hn3
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cutoff_nonneg hc ha hs hn3)]
  exact (cutoff_upper hS hc hs hn3 hn).trans_lt (by linarith)

end
end SP
