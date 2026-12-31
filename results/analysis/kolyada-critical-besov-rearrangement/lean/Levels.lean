import Function
open Set Finset Filter
open scoped BigOperators Topology
namespace Kolyada
noncomputable section

theorem S_far_left {x : ℝ} (hx : x ≤ -1) : S x ≤ 4/3 := by
  by_cases h3 : x ≤ -3
  · rw [S_left h3]; norm_num
  by_cases h2 : x ≤ -2
  · rw [S_low (by linarith) h2]
    have hp := pow_le_pow_left₀ (show 0 ≤ x+3 by linarith) (show x+3 ≤ 1 by linarith) 3
    norm_num at hp
    linarith
  rw [S_low2 (by linarith) hx]
  have hp := pow_le_pow_left₀ (show 0 ≤ x+3 by linarith) (show x+3 ≤ 2 by linarith) 3
  norm_num at hp
  nlinarith [pow_nonneg (show 0 ≤ x+2 by linarith) 3]

theorem S_lt_threshold {x t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2) (hx : x < -t) :
    S x < 2-t := by
  by_cases h : x ≤ -1
  · linarith [S_far_left h]
  rw [S_mid (by linarith) (by linarith)]
  linarith

theorem S_ge_threshold {x t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2) (hx : -t ≤ x) :
    2-t ≤ S x := by
  by_cases h : x ≤ 1
  · rw [S_mid (by linarith) h]; linarith
  linarith [S_above_mid (show 0 < x by linarith)]

theorem threshold_sum {j : ℕ} (δ : ℝ) :
    (∑ i ∈ range (count j), a j*scale j i*(2-δ/scale j i)) =
      drop j/2-slope j*δ := by
  have he (i : ℕ) : a j*scale j i*(2-δ/scale j i) = 2*a j*scale j i-a j*δ := by
    field_simp [(scale_pos j i).ne']
    <;> ring
  simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,drop,slope,diamSum]
  ring

theorem threshold_pos {j : ℕ} {δ : ℝ} (hδ : δ ≤ eps j) :
    0 < drop j/2-slope j*δ := by
  rw [← threshold_sum δ]
  apply Finset.sum_pos
  · intro i hi
    have HD := hδ.trans (eps_le_scale (j:=j) (mem_range.mp hi))
    have ht : δ/scale j i ≤ 1/2 := (div_le_iff₀ (scale_pos _ _)).2 (by linarith)
    exact mul_pos (mul_pos (a_pos _) (scale_pos _ _)) (by linarith)
  · exact ⟨0,mem_range.mpr (count_pos j)⟩

theorem connector_lt {j : ℕ} {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ eps j) (hx : x < c j-δ) :
    connector j x < drop j/2-slope j*δ := by
  unfold connector
  rw [← threshold_sum δ]
  have hterm (i : ℕ) (hi : i ∈ range (count j)) :
      atom (a j) (scale j i) (c j) x < a j*scale j i*(2-δ/scale j i) := by
    have ht0 : 0 ≤ δ/scale j i := div_nonneg hδ0 (scale_pos _ _).le
    have ht1 : δ/scale j i ≤ 1/2 := (div_le_iff₀ (scale_pos _ _)).2 (by
      linarith [hδ.trans (eps_le_scale (j:=j) (mem_range.mp hi))])
    have hxt : (x-c j)/scale j i < -(δ/scale j i) := by
      rw [← neg_div]
      exact div_lt_div_of_pos_right (by linarith) (scale_pos _ _)
    exact mul_lt_mul_of_pos_left (S_lt_threshold ht0 ht1 hxt) (mul_pos (a_pos _) (scale_pos _ _))
  apply sum_lt_sum (fun i hi => (hterm i hi).le)
  exact ⟨0,mem_range.mpr (count_pos j),hterm 0 (mem_range.mpr (count_pos j))⟩

theorem connector_ge {j : ℕ} {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ eps j) (hx : c j-δ ≤ x) :
    drop j/2-slope j*δ ≤ connector j x := by
  unfold connector
  rw [← threshold_sum δ]
  apply sum_le_sum
  intro i hi
  have ht0 : 0 ≤ δ/scale j i := div_nonneg hδ0 (scale_pos _ _).le
  have ht1 : δ/scale j i ≤ 1/2 := (div_le_iff₀ (scale_pos _ _)).2 (by
    linarith [hδ.trans (eps_le_scale (j:=j) (mem_range.mp hi))])
  have hxt : -(δ/scale j i) ≤ (x-c j)/scale j i := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (scale_pos _ _).le
  exact mul_le_mul_of_nonneg_left (S_ge_threshold ht0 ht1 hxt) (mul_nonneg (a_pos _).le (scale_pos _ _).le)

theorem superlevel_exact {j : ℕ} {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ eps j) :
    middle j+slope j*δ < f x ↔ x < c j-δ := by
  have hs : start j < c j-δ := by unfold c; linarith [r_pos j,eps_le_r j]
  have he : c j-δ < start j+6*r j := by unfold c; linarith [r_pos j]
  have hthr := threshold_pos hδ
  by_cases hbefore : x ≤ start j
  · have hf := f_before hbefore
    have hleft : middle j+slope j*δ < f x := by unfold middle; linarith
    have hright : x < c j-δ := hbefore.trans_lt hs
    simp [hleft,hright]
  by_cases hafter : start (j+1) ≤ x
  · have hf := f_after hafter
    rw [height_succ] at hf
    have hleft : ¬middle j+slope j*δ < f x := by unfold middle; nlinarith [drop_pos j,mul_nonneg (slope_pos j).le hδ0]
    have hright : ¬x < c j-δ := by rw [start_succ] at hafter; linarith [r_pos j]
    simp [hleft,hright]
  by_cases hconn : x ≤ start j+6*r j
  · rw [f_on_connector (by linarith) hconn]
    unfold middle
    constructor
    · intro h
      by_contra! hneg
      have hh := connector_ge hδ0 hδ hneg
      linarith
    · intro h
      have hh := connector_lt hδ0 hδ h
      linarith
  · have hf := f_on_bump_le (by linarith : start j+6*r j ≤ x) (by linarith : x ≤ start (j+1))
    have hleft : ¬middle j+slope j*δ < f x := by nlinarith [mul_nonneg (slope_pos j).le hδ0]
    have hright : ¬x < c j-δ := by linarith
    simp [hleft,hright]

theorem middle_positive (j : ℕ) : 0 < middle j := by
  have h : f (start j+12*r j) = middle j := f_plateau le_rfl (by linarith [r_pos j])
  rw [← h]
  exact f_pos _
end
end Kolyada
