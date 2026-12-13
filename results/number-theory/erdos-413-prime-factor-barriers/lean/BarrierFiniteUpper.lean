import BarrierLabels
import BarrierTail
open scoped BigOperators
namespace OSP.Erdos413
open scoped Classical in
theorem finite_upper_from_truncated_transfer {I J P : Type*}
    (A : Finset I) (J₀ : Finset J) (P₀ : Finset P) (V : I → J → ℕ)
    (z : J → ℝ) (b : J → ℕ) (u : I → P → ℝ) (v : P → ℝ)
    (hz0 : ∀ j ∈ J₀, 0 < z j) (hz1 : ∀ j ∈ J₀, z j ≤ 1)
    (hu : ∀ i ∈ A, ∀ p ∈ P₀, u i p ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ p ∈ P₀, v p ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i ∈ A, (∏ j ∈ J₀, z j ^ V i j) = ∏ p ∈ P₀, (1-u i p))
    (r : ℕ) (err : ℝ)
    (hc : (∑ i ∈ A, symTrunc P₀ (u i) (2*r)) ≤ A.card * symTrunc P₀ v (2*r) + err) :
    (A.filter (fun i => ∀ j ∈ J₀, V i j ≤ b j)).card ≤
        (A.card * ((∏ p ∈ P₀, (1-v p)) +
          (∑ t ∈ P₀.powersetCard (2*r+1), ∏ p ∈ t, v p)) + err) /
        (∏ j ∈ J₀, z j ^ b j) := by
  classical
  have hd : 0 < ∏ j ∈ J₀, z j ^ b j := Finset.prod_pos fun i hi => pow_pos (hz0 i hi) _
  refine (weighted_event_bound A J₀ z b V hz0 hz1).trans (div_le_div_of_nonneg_right ?_ hd.le)
  calc
    (∑ i ∈ A, ∏ j ∈ J₀, z j ^ V i j) ≤ ∑ i ∈ A, symTrunc P₀ (u i) (2*r) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hw i hi]
      exact (symmetric_bonferroni P₀ (u i) (hu i hi)).1 r
    _ ≤ _ := by
      have hb := (sub_le_iff_le_add).mp (symmetric_weighted_tail P₀ v hv r).2
      rw [add_comm] at hb
      exact hc.trans (add_le_add
        (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg A.card)) (le_refl err))

#print axioms finite_upper_from_truncated_transfer
end OSP.Erdos413
