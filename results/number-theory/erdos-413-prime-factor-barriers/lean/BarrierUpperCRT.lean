import BarrierFiniteUpper
import BarrierTruncTransfer
open scoped BigOperators
namespace OSP.Erdos413
open scoped Classical in
theorem finite_upper_coprime_labels {J P : Type*}
    (J₀ : Finset J) (P₀ : Finset P) (q : P → ℕ)
    (hq : ∀ i ∈ P₀, q i ≠ 0)
    (hp : Set.Pairwise (P₀ : Set P) (fun i j => (q i).Coprime (q j)))
    (f : P → ℕ → ℝ) (N r : ℕ) (V : ℕ → J → ℕ)
    (z : J → ℝ) (b : J → ℕ)
    (hz0 : ∀ j ∈ J₀, 0 < z j) (hz1 : ∀ j ∈ J₀, z j ≤ 1)
    (hf : ∀ i ∈ P₀, ∀ j < q i, f i j ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ n ∈ Finset.range N, (∏ j ∈ J₀, z j ^ V n j) =
       ∏ p ∈ P₀, (1-f p (n % q p))) :
    let v := fun i => (∑ j ∈ Finset.range (q i), f i j) / q i
    let err := ∑ t ∈ P₀.powerset, if t.card ≤ 2*r then
      ∏ i ∈ t, ∑ j ∈ Finset.range (q i), |f i j| else 0
    ((Finset.range N).filter (fun n => ∀ j ∈ J₀, V n j ≤ b j)).card ≤
        (N * ((∏ p ∈ P₀, (1-v p)) +
          (∑ t ∈ P₀.powersetCard (2*r+1), ∏ p ∈ t, v p)) + err) /
        (∏ j ∈ J₀, z j ^ b j) := by
  dsimp only
  have hh (i : P) (hi : i ∈ P₀) :
      (∑ j ∈ Finset.range (q i), f i j) / q i ∈ Set.Icc (0:ℝ) 1 := by
    have hpos : (0:ℝ) < q i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hq i hi))
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun j hj => (hf i hi j (Finset.mem_range.mp hj)).1)
        hpos.le
    · apply (div_le_iff₀ hpos).2
      have hh := Finset.sum_le_sum (s := Finset.range (q i))
        (fun j hj => (hf i hi j (Finset.mem_range.mp hj)).2)
      simpa using hh
  have htransfer := (abs_le.mp (truncated_residue_transfer P₀ q hq hp f N (2*r))).2
  have hbound := (sub_le_iff_le_add).mp htransfer
  rw [add_comm] at hbound
  simpa only [Finset.card_range] using
    finite_upper_from_truncated_transfer (Finset.range N) J₀ P₀ V z b
      (fun n p => f p (n % q p)) (fun p => (∑ j ∈ Finset.range (q p), f p j) / q p)
      hz0 hz1 (fun n _ p hp => hf p hp _ (Nat.mod_lt n (Nat.pos_of_ne_zero (hq p hp))))
      hh hw r _ (by simpa only [Finset.card_range] using hbound)

#print axioms finite_upper_coprime_labels
end OSP.Erdos413
