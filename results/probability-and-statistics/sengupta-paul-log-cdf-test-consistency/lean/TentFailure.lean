import TentPath
import PositiveCutoff
import SmallProb
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section
lemma tent_failure (hS : SpacingInput) {w : ℕ→ℕ→ℝ} {α : ℝ} {c : ℕ→ℝ} {m M : ℝ}
    (hc : CutValid w α c) (ha : 0 < α) (hs : α < 1) (hm : 0 < m) (hM : 0 ≤ M)
    (hw : ∀ n j, 1 < j → j < n → m ≤ w n j ∧ w n j ≤ M) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧ ∃ b : ℝ≥0∞, b < 1 ∧ ∀ᶠ n in atTop,
      Cut.tail μ (D (Tent.Q e) w n) (c n) ≤ b := by
  obtain ⟨a,ha',hc'⟩ := cutoff_positive hS hc ha hs hm (fun n j hj hjn => (hw n j hj hjn).1)
  let e := min (1/4) (a/(16*(M+1)))
  have ep : 0 < e := lt_min (by norm_num) (by positivity)
  have es : e ≤ 1/2 := (min_le_left ..).trans (by norm_num)
  let A : Set Ω := {ω | ∀ j : ℕ, 0 < j → |err (xarr ω) j|<e}
  have hA : MeasurableSet A := by
    have E : A = ⋂ j : ℕ, if 0 < j then {ω : Ω | |err (xarr ω) j|<e} else univ := by
      ext ω; simp only [A,mem_setOf_eq,mem_iInter]
      constructor
      · intro h j; split <;> first | exact h j ‹_› | exact Set.mem_univ _
      · intro h j hj; simpa [hj] using h j
    rw [E]
    apply MeasurableSet.iInter; intro j
    split
    · exact measurableSet_lt (continuous_abs.measurable.comp ((measurable_const : Measurable (fun _ : Ω => logRank j)).sub (xarr_meas j))) measurable_const
    · exact MeasurableSet.univ
  have Apos : 0 < μ A := small_log ep
  let C (n : ℕ) := {ω : Ω | D (Tent.Q e) w n ω ≤ c n}
  have hC : ∀ n, MeasurableSet (C n) := fun n => measurableSet_le (D_meas (Tent.q_meas e) w n) measurable_const
  have hyp : ∀ᵐ ω ∂μ, ω∈A → ∀ᶠ n in atTop, ω∈C n := by
    filter_upwards [eval_pos,law_slln] with ω hp hl
    intro hω
    have H : Tendsto (fun n : ℕ => Real.log (gamma ω (n+1)/n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp (next_ratio hl)
    have J : Tendsto (fun n : ℕ => |Real.log (gamma ω (n+1)/n)|) atTop (𝓝 0) := by simpa using H.abs
    filter_upwards [hc', J.eventually (gt_mem_nhds ep), eventually_ge_atTop 1] with n hn hn' hn1
    have B := tent_path (w := w) ep es ep.le hM hp (fun j hj => (hω j hj).le) (by omega : 0 < n)
      (fun n j hj hjn => ⟨hm.le.trans (hw n j hj hjn).1,(hw n j hj hjn).2⟩)
    have K : 2*M*(e+e+|Real.log (gamma ω (n+1)/n)|) ≤ a := by
      have E : e ≤ a/(16*(M+1)) := min_le_right ..
      have F := (le_div_iff₀ (by positivity : 0 < 16*(M+1))).1 E
      nlinarith [mul_nonneg hM (sub_nonneg.mpr (show |Real.log (gamma ω (n+1)/n)|≤e from hn'.le))]
    exact B.trans (K.trans hn)
  have HL := Cut.prob_limit μ hA hC hyp
  have Ap : 0 < μ A/2 := ENNReal.div_pos Apos.ne' (by norm_num)
  have Alb : μ A/2 < μ A := (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).2 (by
    rw [mul_two]; exact ENNReal.lt_add_right (measure_ne_top μ A) Apos.ne')
  have hfin : μ A/2 ≠ ∞ := by finiteness
  refine ⟨e,ep,es,1-μ A/2,ENNReal.sub_lt_self (by simp) (by simp) Ap.ne',?_⟩
  filter_upwards [HL.eventually (lt_mem_nhds Alb)] with n hn
  have H : μ A/2 ≤ μ (C n) := hn.le.trans (measure_mono inter_subset_right)
  have E : {ω : Ω | c n < D (Tent.Q e) w n ω} = (C n)ᶜ := by ext ω; simp [C]
  rw [Cut.tail,E,measure_compl (hC n) (measure_ne_top μ (C n)),measure_univ]
  exact tsub_le_tsub_left H _
end
end SP
