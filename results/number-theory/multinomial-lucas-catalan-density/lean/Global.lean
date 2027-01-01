import Finite
open Finset
namespace LucasDensity

theorem finite_uniform {α : Type*} (S : Finset α) (F : α → ℕ → Prop)
    (h : ∀ a ∈ S, ∃ K, ∀ k, K ≤ k → F a k) :
    ∃ K, ∀ k, K ≤ k → ∀ a ∈ S, F a k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ _ h => False.elim (notMem_empty _ h)⟩
  | @insert a S ha ih =>
    obtain ⟨K1,hK1⟩ := h a (mem_insert_self _ _)
    obtain ⟨K2,hK2⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    refine ⟨max K1 K2, ?_⟩
    intro k hk b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hK1 k ((le_max_left _ _).trans hk)
    · exact hK2 k ((le_max_right _ _).trans hk) b hb

theorem global_blocks (source : RankSource) (P Q : ℤ) (hreg : Regular P Q) (l : ℕ) (hl : 0 < l) :
    ∃ d C K : ℕ, 0 < d ∧ 0 < C ∧
      ∀ k X : ℕ, K ≤ k → (2^d)^k ≤ X →
        2^k*(bad (lucas P Q) l X).card ≤ C*X := by
  let U := lucas P Q
  let S := smallPrimes U l
  let B := firstProd U l + 2
  let d := 16*l*B
  have hd : 0 < d := by dsimp [d,B]; positivity
  have hU : ∀ n, 0 < n → U n ≠ 0 := hreg.2.2.2.2
  have heach : ∀ p ∈ S, ∃ K, ∀ k, K ≤ k →
      ∀ X, (2^d)^k ≤ X → 2^k*(badP U p l X).card ≤ (2+l)*X := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    letI : Fact p.Prime := ⟨hprime⟩
    obtain ⟨h0,h1⟩ := source P Q hreg p hprime
    by_cases hQ : (p : ℤ) ∣ Q
    · refine ⟨0, fun k _ X _ => ?_⟩
      have hh : badP U p l X = ∅ := by
        ext n
        simp [badP, val_no_rank hU p (h0 hQ)]
      rw [hh]; simp
    · obtain ⟨D⟩ := h1 hQ
      by_cases hr : D.rho ≤ l
      · refine ⟨A D + D.delta, ?_⟩
        intro k hk X hX
        have hpB : p ≤ B := (Nat.le_of_mem_primeFactors hp).trans (by dsimp [B]; omega)
        have hp2 : p ≤ 2^B := hpB.trans (Nat.lt_two_pow_self (n:=B)).le
        have hpM : p^(8*(2*l*k)) ≤ X := by
          calc
            _ ≤ (2^B)^(8*(2*l*k)) := Nat.pow_le_pow_left hp2 _
            _ = (2^d)^k := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              dsimp [d]
              ring
            _ ≤ _ := hX
        exact (local_count hU p D l k X hl hk hpM).trans (Nat.mul_le_mul_right _ (by omega))
      · refine ⟨0, fun k _ X _ => ?_⟩
        have hnone : ∀ n, ¬ padicValRat p (catalan U l n) < 0 :=
          fun n => not_lt_of_ge (rank_cutoff hU p D l n hl (by omega))
        have hh : badP U p l X = ∅ := by ext n; simp [badP, hnone]
        rw [hh]; simp
  obtain ⟨K,hK⟩ := finite_uniform S
    (fun p k => ∀ X, (2^d)^k ≤ X → 2^k*(badP U p l X).card ≤ (2+l)*X) heach
  refine ⟨d,S.card*(2+l)+1,K,hd,by omega,?_⟩
  intro k X hk hX
  calc
    _ ≤ 2^k*(S.biUnion (fun p => badP U p l X)).card :=
      Nat.mul_le_mul_left _ (card_le_card (bad_cover source P Q hreg l hl X))
    _ ≤ 2^k*(∑ p ∈ S, (badP U p l X).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ p ∈ S, 2^k*(badP U p l X).card := mul_sum _ _ _
    _ ≤ ∑ _p ∈ S, (2+l)*X := sum_le_sum (fun p hp => hK k hk p hp X hX)
    _ = S.card*((2+l)*X) := by simp
    _ ≤ _ := by nlinarith
end LucasDensity
