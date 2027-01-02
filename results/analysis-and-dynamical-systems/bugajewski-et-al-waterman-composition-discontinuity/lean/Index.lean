import LogWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Real Filter Finset
open scoped Topology
namespace Water
noncomputable section
def ps (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, w i
lemma psStep (w : ℕ → ℝ) (n : ℕ) :
    ps w (2*(n+1)) = ps w (2*n) + w (2*n) + w (2*n+1) := by
  unfold ps
  rw [Nat.mul_succ, sum_range_succ, sum_range_succ]
lemma psDouble (w : ℕ → ℝ) (hw : Waterman w)
    (h : ∀ c : ℝ, c < 2 → ∀ᶠ i : ℕ in atTop, c*w i ≤ w (2*i)+w (2*i+1)) :
    Tendsto (fun n => ps w (2*n)/ps w n) atTop (𝓝 2) := by
  have ht : Tendsto (ps w) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (hw.1 i).le)).mp hw.2.2
  have up (n : ℕ) : ps w (2*n) ≤ 2*ps w n := by
    induction n with
    | zero => simp [ps]
    | succ n ih =>
      rw [psStep, show ps w (n+1) = ps w n + w n from sum_range_succ _ _]
      linarith [hw.2.1 (show n ≤ 2*n by omega),hw.2.1 (show n ≤ 2*n+1 by omega)]
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c,hbc,hc⟩ := exists_between hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h c hc)
    let D := c*ps w N - ps w (2*N)
    have low (n : ℕ) (hn : N ≤ n) : c*ps w n - D ≤ ps w (2*n) := by
      induction n, hn using Nat.le_induction with
      | base => unfold D; linarith
      | succ n hn ih =>
        rw [psStep, show ps w (n+1) = ps w n + w n from sum_range_succ _ _]
        linarith [hN n hn]
    filter_upwards [eventually_ge_atTop N,ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop (D/(c-b)))] with n hn hp hg
    rw [lt_div_iff₀ hp]
    linarith [low n hn, (div_lt_iff₀ (sub_pos.mpr hbc)).mp hg]
  · intro b hb
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hp
    exact lt_of_le_of_lt ((div_le_iff₀ hp).mpr (up n)) hb
lemma logDouble {α : ℝ} (ha : 0 < α) :
    Tendsto (fun n => ps (wlog α) (2*n)/ps (wlog α) n) atTop (𝓝 2) := by
  have hw := log_water ha
  apply psDouble _ hw
  intro c hc
  have lt : Tendsto (fun i : ℕ => log ((i:ℝ)+2)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop)
  have tt : Tendsto (fun i : ℕ => 1 + log 2/log ((i:ℝ)+2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (lt.const_div_atTop (log 2))
  have tv : Tendsto (fun i : ℕ => (1 + log 2/log ((i:ℝ)+2))^(-α)) atTop (𝓝 1) := by
    simpa using tt.rpow_const (p := -α) (Or.inl one_ne_zero)
  filter_upwards [tv.eventually (lt_mem_nhds (by linarith : c/2 < 1))] with i hi
  have hp := lp i
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h : log (((2*i+1:ℕ):ℝ)+2) ≤ (1+log 2/log ((i:ℝ)+2))*log ((i:ℝ)+2) := by
    calc
      _ ≤ log (2*((i:ℝ)+2)) := by
        apply log_le_log (by positivity)
        push_cast
        linarith
      _ = _ := by
        rw [Real.log_mul (by norm_num) (show (i:ℝ)+2≠0 by positivity),add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
        ring
  have hl : c/2 * wlog α i ≤ wlog α (2*i+1) := by
    apply (mul_le_mul_of_nonneg_right hi.le (hw.1 i).le).trans
    unfold wlog
    rw [← Real.mul_rpow (by positivity) hp.le,Real.rpow_neg (by positivity),
        Real.rpow_neg (lp _).le,← one_div,← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (lp _) _)
      (Real.rpow_le_rpow (lp _).le h ha.le)
  linarith [hw.2.1 (show 2*i ≤ 2*i+1 by omega)]
end
end Water
