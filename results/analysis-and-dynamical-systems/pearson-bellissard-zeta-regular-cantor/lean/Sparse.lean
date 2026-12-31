import RankMatch
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Filter Finset Topology
namespace PB
theorem sparse_diff (a b : ℕ → ℝ) (N : ℕ) (hd : ∀ i, |a i-b i| ≤ 1)
    (he : ∀ i ≥ N, ¬ Force i → a i = b i) :
    Tendsto (fun n : ℕ => ((∑ i ∈ range n, a i) - ∑ i ∈ range n, b i)/(n:ℝ))
      atTop (𝓝 0) := by
  classical
  have hb (n : ℕ) : |(∑ i ∈ range n, a i) - ∑ i ∈ range n, b i| ≤
      (N:ℝ) + (n.sqrt:ℝ) + 1 := by
    let S := range N ∪ (range n).filter Force
    have hS : S.card ≤ N + (n.sqrt + 1) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_range N).le (force_card_bound n))
    rw [← sum_sub_distrib]
    have hzero : ∑ i ∈ range n, (a i-b i) =
        ∑ i ∈ (range n ∩ S), (a i-b i) := by
      symm
      apply sum_subset inter_subset_left
      intro i hi hni
      have h : i ∉ S := fun h => hni (mem_inter.mpr ⟨hi,h⟩)
      apply sub_eq_zero.mpr
      apply he
      · exact le_of_not_gt (fun hl => h (mem_union_left _ (mem_range.mpr hl)))
      · exact fun hf => h (mem_union_right _ (mem_filter.mpr ⟨hi,hf⟩))
    rw [hzero]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hd i).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_one, add_assoc]
    exact_mod_cast (card_le_card (show range n ∩ S ⊆ S from inter_subset_right)).trans hS
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((2*(N:ℝ)+2+1/ε)/ε)), eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs : (n.sqrt:ℝ)*(n.sqrt:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le n
  have h₁ := (div_lt_iff₀ hε).mp hn
  have h₂ : (n.sqrt:ℝ) ≤ ε*n/2 + 1/(2*ε) := by
    calc
      _ ≤ (ε^2*(n:ℝ)+1)/(2*ε) := by
        apply (le_div_iff₀ (by positivity : 0<2*ε)).mpr
        nlinarith only [sq_nonneg (ε*(n.sqrt:ℝ)-1),mul_le_mul_of_nonneg_left hs (sq_nonneg ε)]
      _ = _ := by field_simp
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h₃ : 1/ε = 2*(1/(2*ε)) := by field_simp
  linarith [hb n, show 0 ≤ (N:ℝ) by positivity]
end PB
