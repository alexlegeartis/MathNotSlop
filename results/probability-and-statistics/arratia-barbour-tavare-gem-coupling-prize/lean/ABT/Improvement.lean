import ABT.Value

/-! From conditional savings to a strictly positive logarithmic improvement. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

lemma count_step (m : ℕ) {e : ℝ} (he : 0 ≤ e) :
    countGood m e = mark m e + ∫ p, cont none m e p := by
  simpa [charge] using (value_step none m he).2

/-- Expected count of good starts. This uses neither independence of the indicators
nor an asymptotic result about the natural coupling. -/
theorem count_lower (m : ℕ) {e : ℝ} (he : 0 ≤ e) : potential m e ≤ countGood m e := by
  induction m using Nat.strong_induction_on generalizing e with
  | h m ih =>
    rw [count_step m he]
    rcases le_total m cutoff with hsmall|hlarge
    · exact (potential_small hsmall he).trans
        (le_add_of_nonneg_right (integral_nonneg fun p ↦ value_nn _ _ _))
    · have hm : 0 < m := lt_of_lt_of_le (show 0 < cutoff by decide) hlarge
      apply (potential_step hlarge he).trans
      apply add_le_add_right
      exact integral_mono (int_potential m he) (value_step none m he).1
        (fun p ↦ ih _ (last_lt hm p) (finish_nn m he p))

lemma empty_count (e : ℝ) : countGood 0 e = 0 := by
  have h : ∀ (w : Ω) i, term none 0 e w i = 0 := by
    intro w i
    induction i generalizing e w with
    | zero => simp [term,charge,mark,Good]
    | succ i ih => simp only [term,last,k₀,step_zero]; exact ih _ _
  simp [countGood,value,total,h]

lemma empty_cost (e : ℝ) : D true 0 e = D false 0 e := by
  have h : ∀ (w : Ω) i, term (some true) 0 e w i = term (some false) 0 e w i := by
    intro w i
    induction i generalizing e w with
    | zero => simp [term,charge,cost,mid,Good]
    | succ i ih => simp only [term,last,k₀,step_zero]; exact ih _ _
  simp [D,value,total,h]

theorem cumulative (m : ℕ) {e : ℝ} (he : 0 ≤ e) :
    γ * countGood m e ≤ D false m e - D true m e := by
  induction m using Nat.strong_induction_on generalizing e with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm,empty_cost,empty_count]
    have hγ := mean_saving m e ((int_cost false m he).sub (int_cost true m he))
    unfold saving at hγ
    rw [integral_sub (int_cost false m he) (int_cost true m he)] at hγ
    have h : (∫ p, γ * cont none m e p) ≤
        ∫ p, cont (some false) m e p - cont (some true) m e p := by
      apply integral_mono ((value_step none m he).1.const_mul γ)
        ((value_step (some false) m he).1.sub (value_step (some true) m he).1)
      exact fun p ↦ ih _ (last_lt (Nat.pos_of_ne_zero hm) p) (finish_nn m he p)
    rw [integral_const_mul,integral_sub (value_step _ _ he).1 (value_step _ _ he).1] at h
    rw [count_step m he, D, D, (value_step (some false) m he).2, (value_step (some true) m he).2]
    simp only [charge]
    linarith

def δ : ℝ := γ * η / 32
lemma δ_pos : 0 < δ := by unfold δ γ η; positivity
lemma log_le_H {n : ℕ} (hn : 0 < n) : Real.log n ≤ H n := by
  apply le_trans _ (log_add_one_le_harmonic n)
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.le_succ n

lemma eventually_count :
    ∀ᶠ n : ℕ in atTop, η/32 * Real.log n ≤ countGood n 0 := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop (2*H cutoff))]
    with n hn h
  change 2*H cutoff ≤ Real.log (n:ℝ) at h
  apply le_trans _ (count_lower n le_rfl)
  unfold potential η
  linarith [log_le_H hn,(mark_range n 0).1,H_nn cutoff]

theorem log_gain :
    ∀ᶠ n : ℕ in atTop, D true n 0 ≤ D false n 0 - δ * Real.log n := by
  filter_upwards [eventually_count] with n hn
  have g := mul_le_mul_of_nonneg_left hn (show 0 ≤ γ by unfold γ; positivity)
  unfold δ
  linarith [cumulative n (e := 0) le_rfl]

end ABT
