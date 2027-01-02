import Base
open Finset
namespace CMVW
lemma weighted_drift (w y g e : ℕ → ℝ)
    (low : ∀ i, 200 - w i ≤ y i)
    (move : ∀ i, g (i+1) - g i = y i / ((i:ℝ)+800))
    (dr : ∀ i, (w (i+1)^2-w i^2)/((i:ℝ)+800) ≤
      e i + (17-w i/2)/((i:ℝ)+800)) (n : ℕ) :
    166*(∑ i ∈ range n, 1/((i:ℝ)+800)) + g 0 - 2*w 0^2/800 ≤
      g n + 2*(∑ i ∈ range n, e i) := by
  suffices aux : ∀ m : ℕ,
      166*(∑ i ∈ range m, 1/((i:ℝ)+800)) + g 0 - 2*w 0^2/800 +
        2*w m^2/((m:ℝ)+800) ≤ g m + 2*(∑ i ∈ range m, e i) by
    exact le_trans (le_add_of_nonneg_right (by positivity)) (aux n)
  intro m
  induction m with
  | zero => simp <;> linarith
  | succ i ih =>
    rw [sum_range_succ,sum_range_succ]
    have d : 0 < (i:ℝ)+800 := by positivity
    have m1 := div_le_div_of_nonneg_right (low i) d.le
    have m2 : 2*w (i+1)^2/(((i+1:ℕ):ℝ)+800) ≤ 2*w (i+1)^2/((i:ℝ)+800) :=
      div_le_div_of_nonneg_left (by positivity) d (by push_cast; linarith)
    have m3 := dr i
    have m4 := move i
    simp only [div_eq_mul_inv] at m1 m2 m3 m4 ih ⊢
    linarith only [m1,m2,m3,m4,ih]
end CMVW
