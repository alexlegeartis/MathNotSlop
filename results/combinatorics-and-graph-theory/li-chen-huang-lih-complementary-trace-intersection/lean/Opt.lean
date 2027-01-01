import Mathlib.Tactic
namespace Trace
lemma optTotals {N A G H Q Z L : ℝ} (ha : 0 < A) (hg : 0 < G)
    (hq : 0 ≤ Q) (hqa : Q ≤ A) (hz : 0 ≤ Z) (hzq : Q+Z ≤ N)
    (hex : (N/A-1)*Q ≤ Z) (hl : L ≤ N*H+(G-H)*Q-H*Z)
    (hm : max (N*H) (A*G) ≤ L) :
    L = N*H+(G-H)*Q-H*Z ∧
    (N*H < A*G → Q = A) ∧ (A*G < N*H → Q = 0 ∧ Z = 0) ∧
    (N*H = A*G → Z = (N/A-1)*Q) := by
  obtain ⟨hl1,hl2⟩ := max_le_iff.mp hm
  by_cases hh : H ≤ 0
  · have hb : N*H+(G-H)*Q-H*Z ≤ G*Q := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hzq)]
    have hc := mul_le_mul_of_nonneg_left hqa hg.le
    have hn : 0 ≤ N := by linarith
    have hlt : N*H < A*G := lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hn hh) (mul_pos ha hg)
    exact ⟨by linarith, fun _ => by nlinarith, fun h => (hlt.not_gt h).elim, fun h => (hlt.ne h).elim⟩
  have hp := lt_of_not_ge hh
  have hline : A*(N*H+(G-H)*Q-H*Z) ≤ A*(N*H)+(A*G-N*H)*Q := by
    have h := mul_le_mul_of_nonneg_left hex ha.le
    rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ ha.ne'] at h
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  have h1 := mul_le_mul_of_nonneg_left (hl1.trans hl) ha.le
  have h2 := mul_le_mul_of_nonneg_left (hl2.trans hl) ha.le
  have he : L = N*H+(G-H)*Q-H*Z := by
    apply le_antisymm hl
    apply le_of_mul_le_mul_left _ ha
    rcases le_total (A*G) (N*H) with h|h
    · linarith only [hline,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hq,
        mul_le_mul_of_nonneg_left hl1 ha.le]
    · linarith only [hline,mul_le_mul_of_nonneg_left hqa (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left hl2 ha.le]
  refine ⟨he, ?_, ?_, ?_⟩
  · intro h
    apply le_antisymm hqa
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith only [hline,h2]
  · intro h
    have hq0 : Q = 0 := by
      apply le_antisymm _ hq
      apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
      linarith only [hline,h1]
    subst Q
    refine ⟨rfl,le_antisymm ?_ hz⟩
    apply le_of_mul_le_mul_left _ hp
    linarith
  · intro h
    apply le_antisymm _ hex
    apply le_of_mul_le_mul_left _ ha
    rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ ha.ne']
    apply le_of_mul_le_mul_left _ hp
    linarith only [h1,congrArg (fun x : ℝ => x*Q) h]
end Trace
