import Words

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

theorem interval_diff_integrable (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => diff (H n) t/t) volume a b := by
  have hmin : 0 < min a b := lt_min ha hb
  rw [intervalIntegrable_iff]
  apply ((diffH_integrable n).norm.const_mul (1/min a b)).integrableOn.mono'
  · exact ((diff_meas _ (H_meas n)).div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht' : 0 < t := hmin.trans ht.1
    rw [norm_div,Real.norm_of_nonneg ht'.le,one_div,mul_comm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hmin ht.1.le

theorem H_between (n : ℕ) (x b : ℝ) (hx : 0 < x) (hb : 0 < b)
    (hxs : x < ((n+1:ℕ):ℝ)) (hbs : b < ((n+1:ℕ):ℝ)) :
    H (n+1) x = H (n+1) b - (n+1 : ℕ) * ∫ t in b..x, diff (H n) t/t := by
  rw [H_eq_rec n x hx hxs,H_eq_rec n b hb hbs,
    ← intervalIntegral.integral_add_adjacent_intervals
        (interval_diff_integrable n b x hb hx)
        (interval_diff_integrable n x ((n+1:ℕ):ℝ) hx (by positivity))]
  ring

theorem cell_shift (j : ℕ) (x : ℝ) (h : x ∈ cell (j+1)) :
    x-1 ∈ cell j := by
  unfold cell at h ⊢
  push_cast at h ⊢
  constructor <;> linarith [h.1,h.2]
theorem mid_succ (j : ℕ) : mid (j+1) = mid j+1 := by unfold mid; push_cast; ring

/-- Shift the preceding representation by one without increasing word length. -/
theorem shifted_rep (n j : ℕ)
    (ih : ∀ i, ∃ L : Terms, Good n L ∧ EqOn (H n) (evalTerms (mid i) L) (cell i)) :
    ∃ M : Terms, (∀ c ∈ M, c.2.length ≤ n ∧ ∀ a ∈ c.2, a < n+1) ∧
      EqOn (fun x => H n (x-1)) (evalTerms (mid j) M) (cell j) := by
  cases j with
  | zero =>
    refine ⟨[],by simp,?_⟩
    intro x hx
    have hx' : x-1 ≤ 0 := by unfold cell at hx; norm_num at hx; linarith [hx.2]
    simp [H_zero_nonpos n (x-1) hx',evalTerms]
  | succ j =>
    obtain ⟨L,hL,hEq⟩ := ih j
    refine ⟨shifted L,good_shifted hL,?_⟩
    intro x hx
    have ht := hEq (cell_shift j x hx)
    change H n (x-1) = evalTerms (mid j) L (x-1) at ht
    change H n (x-1) = evalTerms (mid (j+1)) (shifted L) x
    rw [ht,mid_succ,← eval_shift (mid j) (x-1) L]
    simp

theorem H_rep (n : ℕ) :
    ∀ j, ∃ L : Terms, Good n L ∧ EqOn (H n) (evalTerms (mid j) L) (cell j) := by
  induction n with
  | zero =>
    intro j
    refine ⟨[(1,[])],good_const _ _,?_⟩
    intro x hx
    simp [H,cell_pos j hx,evalTerms,wordEval]
  | succ n ih =>
    intro j
    by_cases hj : n+1 ≤ j
    · refine ⟨[],good_nil _,?_⟩
      intro x hx
      have hh : ((n+1:ℕ):ℝ) ≤ x := (by exact_mod_cast hj : ((n+1:ℕ):ℝ) ≤ (j:ℝ)).trans hx.1.le
      simp [H_zero_above n x hh,evalTerms]
    · have hjs : j < n+1 := not_le.mp hj
      have hj' : j+1 ≤ n+1 := by omega
      have hxb (x : ℝ) (hx : x ∈ cell j) : x < ((n+1:ℕ):ℝ) := by
        have hcast : ((j+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hj'
        exact hx.2.trans_le (by simpa using hcast)
      obtain ⟨L,hL,hEL⟩ := ih j
      obtain ⟨M,hM,hEM⟩ := shifted_rep n j ih
      let N := L ++ scaled (-1) M
      have hN : ∀ c ∈ N, c.2.length ≤ n ∧ ∀ a ∈ c.2, a < n+1 := by
        intro c hc
        rcases List.mem_append.1 hc with h|h
        · exact ⟨(hL c h).1,fun a ha => Nat.lt_succ_of_lt ((hL c h).2 a ha)⟩
        · obtain ⟨d,hd,rfl⟩ := List.mem_map.1 h
          exact hM d hd
      have hP : Good (n+1) (pref 0 N) := by
        intro c hc
        obtain ⟨d,hd,rfl⟩ := List.mem_map.1 hc
        refine ⟨by simpa using Nat.succ_le_succ (hN d hd).1,?_⟩
        intro a ha
        rcases List.mem_cons.1 ha with h|h
        · simp [h]
        · exact (hN d hd).2 a h
      let E := [(H (n+1) (mid j),[])] ++ scaled (-((n+1:ℕ):ℝ)) (pref 0 N)
      refine ⟨E,good_append (good_const _ _) (good_scaled hP _),?_⟩
      intro x hx
      rw [H_between n x (mid j) (cell_pos j hx) (cell_pos j (mid_mem j)) (hxb x hx) (hxb (mid j) (mid_mem j))]
      change _ = evalTerms (mid j) E x
      simp only [E,eval_append,eval_scaled]
      have hconst : evalTerms (mid j) [(H (n+1) (mid j),[])] x = H (n+1) (mid j) := by simp [evalTerms,wordEval]
      rw [hconst,eval_pref (mid j) x j 0 (mid_mem j) hx]
      have hh : (∫ t in mid j..x, diff (H n) t/t) =
         ∫ t in mid j..x, evalTerms (mid j) N t/(t-(↑0:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' := uIcc_sub_cell j (mid_mem j) hx ht
        have h1 := hEL ht'
        have h2 := hEM ht'
        change H n t = evalTerms (mid j) L t at h1
        change H n (t-1) = evalTerms (mid j) M t at h2
        change diff (H n) t/t = evalTerms (mid j) N t/(t-(↑0:ℝ))
        dsimp only [N]
        rw [diff,h1,h2,eval_append,eval_scaled]
        simp only [Nat.cast_zero,sub_zero]
        ring
      rw [hh]
      ring

end
end Strauch
