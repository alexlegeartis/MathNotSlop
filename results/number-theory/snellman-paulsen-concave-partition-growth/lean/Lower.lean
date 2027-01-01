import LowerBlocks
import PrimitiveCount
import LowerScale
import Partition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
open scoped BigOperators
open Filter
namespace SP
noncomputable section

abbrev Cum (N : ℕ) := Σ m : Fin (N+1), Parts m.val
def fromSubset (c : ChainPrior) (L : ℕ) : ↥((pool L).powerset) → Cum (SPScale.size L) := by
  intro S
  have hsub : S.val⊆pool L := Finset.mem_powerset.mp S.property
  have hvalid : Valid S.val := valid_subset (universe_valid L) hsub
  have hmass : mass S.val≤SPScale.size L :=
    (mass_le_cost2 hvalid).trans ((cost2_mono hsub).trans (universe_cost L))
  exact ⟨⟨mass S.val,by omega⟩,⟨c.e ⟨S.val,hvalid⟩,size_encoding c _⟩⟩
lemma fromSubset_inj (c : ChainPrior) (L : ℕ) : Function.Injective (fromSubset c L) := by
  intro S T h
  have H := congrArg (fun x : Cum (SPScale.size L)=>x.2.val) h
  apply Subtype.ext
  exact congrArg (fun x : {S : Finset V // Valid S}=>x.val) (c.e.injective H)

lemma cumulative_bound (c : ChainPrior) (L : ℕ) :
    2^(pool L).card ≤ (SPScale.size L+1)*pc (SPScale.size L) := by
  classical
  let N := SPScale.size L
  letI (m : Fin (N+1)) : Fintype (Parts m.val) := Fintype.ofFinite _
  have H := Fintype.card_le_of_injective (fromSubset c L) (fromSubset_inj c L)
  rw [Fintype.card_coe,Finset.card_powerset,Fintype.card_sigma] at H
  refine H.trans ?_
  calc
    _ ≤ ∑ _m : Fin (N+1),pc N := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← Nat.card_eq_fintype_card]
      exact pc_mono (Nat.le_of_lt_succ m.isLt)
    _ = _ := by simp [N]

lemma lower_count (c : ChainPrior) :
    ∀ᶠ L : ℕ in atTop,2^(L*(SPScale.q L)^2/32) ≤ (SPScale.size L+1)*pc (SPScale.size L) := by
  filter_upwards [primitive_card] with L hL
  exact (Nat.pow_le_pow_right (by decide : 0<2) (universe_card_lower L hL)).trans (cumulative_bound c L)

lemma lower_log (c : ChainPrior) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) * Real.log n ^ (2/3:ℝ) ≤
      1280000 * Real.log (pc n) := SPScale.lower pc pc_mono pc_pos (lower_count c)

end
end SP
