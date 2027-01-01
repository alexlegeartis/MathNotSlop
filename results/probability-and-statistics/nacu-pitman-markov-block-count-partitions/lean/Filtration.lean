import SampleHistory
open Finset
namespace EPPF
lemma same_history_iff (s t : Path) (n : ℕ) :
    (∀ i : Fin n, observedHistory s i ↔ observedHistory t i) ↔
    ∀ m ≤ n, blocksSeen s m = blocksSeen t m := by
  have step (u : Path) (m : ℕ) :
      blocksSeen u (m+1) = blocksSeen u m ∨
      blocksSeen u (m+1) = blocksSeen u m + 1 := by
    rw [← key_image_count,← key_image_count,range_add_one,image_insert]
    by_cases h : sampleKey u m ∈ (range m).image (sampleKey u)
    · exact Or.inl (by rw [insert_eq_of_mem h])
    · exact Or.inr (card_insert_of_notMem h)
  constructor
  · intro h m hm
    induction m with
    | zero => simp [← key_image_count]
    | succ m ih =>
      have e := ih (by omega)
      have b := h ⟨m,hm⟩
      rw [history_increment,history_increment] at b
      change blocksSeen s (m+1) = blocksSeen s m + 1 ↔
        blocksSeen t (m+1) = blocksSeen t m + 1 at b
      have h1 := step s m
      have h2 := step t m
      omega
  · intro h i
    rw [history_increment,history_increment,h (i.val+1) i.isLt,h i.val i.isLt.le]
end EPPF
