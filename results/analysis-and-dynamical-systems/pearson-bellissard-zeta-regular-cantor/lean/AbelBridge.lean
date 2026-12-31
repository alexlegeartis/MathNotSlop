import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Topology Finset
namespace AbelBridge
theorem upper (b w : ℕ → ℝ) (C : ℝ)
    (hb : ∀ n, ∑ i ∈ range n, b i ≤ C)
    (hw : ∀ n, 0 ≤ w n) (hm : Antitone w)
    (hs : Summable (fun i => b i * w i)) :
    ∑' i, b i * w i ≤ C * w 0 := by
  have h : ∀ n, (∑ i ∈ range n, b i*w i) +
      (C - ∑ i ∈ range n, b i)*w n ≤ C*w 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have aux := mul_le_mul_of_nonneg_left (hm (Nat.le_succ n)) (sub_nonneg.mpr (hb (n+1)))
      rw [sum_range_succ] at aux
      rw [sum_range_succ, sum_range_succ]
      linarith only [ih,aux]
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun n =>
    le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hb n)) (hw n))) (h n)

theorem from_cesaro (a : ℕ → ℝ) (L : ℝ)
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ range n, a i)/(n:ℝ)) atTop (𝓝 L))
    {u : ℝ} (hu : L < u) :
    ∃ C : ℝ, ∀ n, ∑ i ∈ range n, (a i - u) ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds hu))
  let f (n : ℕ) := ∑ i ∈ range n, (a i-u)
  obtain ⟨C,hC⟩ := ((range (N+1)).finite_toSet.image f).bddAbove
  refine ⟨max C 0, fun n => ?_⟩
  by_cases h : n ≤ N
  · exact (hC (Set.mem_image_of_mem f (show n ∈ (↑(range (N+1)) : Set ℕ) from
      mem_range.mpr (by omega)))).trans (le_max_left _ _)
  · have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have ha : (∑ i ∈ range n, a i)/(n:ℝ) < u := hN n (by omega)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    exact le_trans (by linarith [(div_lt_iff₀ hn).mp ha] : _ ≤ (0:ℝ)) (le_max_right _ _)
end AbelBridge
