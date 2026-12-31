import Record
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def countGT {n : ℕ} (x : Fin n→ℕ) (k : ℕ) : ℕ := (univ.filter (fun i => k<x i)).card

theorem countGT_small {n : ℕ} (x : Fin n→ℕ) (j : ℕ) : ∃ k, countGT x k<j+1 := by
  refine ⟨sumValue x,?_⟩
  have E : univ.filter (fun i : Fin n => sumValue x<x i)=∅ := by
    ext i
    have H : x i≤sumValue x := by unfold sumValue; exact single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp [not_lt_of_ge H]
  simp [countGT,E]

/-- j=0 means largest, j=1 means second largest; zero-padded if j≥n. -/
def orderStat {n : ℕ} (x : Fin n→ℕ) (j : ℕ) : ℕ := Nat.find (countGT_small x j)
def topVector {n : ℕ} (x : Fin n→ℕ) (j : ℕ) : Fin j→ℕ := fun i=>orderStat x i.val

def reconstruct {n : ℕ} (h : ℕ) (z : Fin n→ℕ) : Fin n→ℕ := fun i=>if z i=0 then h else z i-1

def Compatible {n : ℕ} (h : ℕ) (z x : Fin n→ℕ) : Prop :=
  ∀ i, if z i=0 then x i≤h else x i=z i-1 ∧ h≤x i

theorem revealedCount_card {n : ℕ} (z : Fin n→ℕ) :
    revealedCount z=(univ.filter (fun i=>z i≠0)).card := by
  unfold revealedCount
  rw [card_eq_sum_ones,sum_filter]
  apply sum_congr rfl; intro i _; by_cases h:z i=0 <;> simp [h]

theorem top_reconstruct {n j h : ℕ} (z x : Fin n→ℕ) (hc : Compatible h z x)
    (hj : j≤revealedCount z) : topVector x j=topVector (reconstruct h z) j := by
  classical
  funext i
  have H (k : ℕ) : countGT x k < i.val+1 ↔ countGT (reconstruct h z) k < i.val+1 := by
    by_cases hk:h≤k
    · have E : univ.filter (fun l : Fin n => k<x l)=univ.filter (fun l : Fin n => k<reconstruct h z l) := by
        ext l
        simp only [mem_filter,Finset.mem_univ,true_and]
        have hl := hc l
        by_cases hz:z l=0
        · simp only [hz,if_true] at hl
          simp [reconstruct,hz,not_lt_of_ge (hl.trans hk),not_lt_of_ge hk]
        · simp only [hz,if_false] at hl
          simp [reconstruct,hz,hl.1]
      simp only [countGT,E]
    · have hlt : k<h := lt_of_not_ge hk
      have E : revealedCount z≤countGT x k := by
        rw [revealedCount_card,countGT]
        apply Finset.card_le_card
        intro l hl
        simp only [mem_filter,Finset.mem_univ,true_and] at hl ⊢
        have H := hc l
        simp only [hl,if_false] at H
        exact hlt.trans_le H.2
      have E' : revealedCount z≤countGT (reconstruct h z) k := by
        rw [revealedCount_card,countGT]
        apply Finset.card_le_card
        intro l hl
        simp only [mem_filter,Finset.mem_univ,true_and] at hl ⊢
        have H := hc l
        simp only [hl,if_false] at H
        simp only [reconstruct,hl,if_false]
        rw [← H.1]
        exact hlt.trans_le H.2
      have H1 : ¬ (countGT x k < i.val+1) := by omega
      have H2 : ¬ (countGT (reconstruct h z) k < i.val+1) := by omega
      simp [H1,H2]
  unfold topVector orderStat
  apply le_antisymm
  · exact Nat.find_min' (countGT_small x i.val) ((H _).mpr (Nat.find_spec (countGT_small (reconstruct h z) i.val)))
  · exact Nat.find_min' (countGT_small (reconstruct h z) i.val) ((H _).mp (Nat.find_spec (countGT_small x i.val)))

theorem incompatible_zero {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) {n : ℕ} (x : Fin n→ℕ×ℕ)
    (h : ¬ Compatible s.cutoff (recordMap x) (valueMap x)) : iidMass (markedLaw s) x=0 := by
  classical
  unfold Compatible at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have H : markedLaw s (x i)=0 := by
    change jMass a s.high s.low (x i).1 (x i).2=0
    simp only [recordMap,valueMap] at hi
    cases hz : (x i).1 with
    | zero =>
      simp only [hz,if_true,not_le] at hi
      rw [jMass,s.low_support _ hi,mul_zero]
    | succ k =>
      simp only [hz,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] at hi
      by_cases he : (x i).2=k
      · have hk : k<s.cutoff := by omega
        simp [jMass,he,s.high_support _ hk]
      · simp [jMass,he]
  unfold iidMass
  rw [← prod_erase_mul _ _ (mem_univ i),H,mul_zero]

theorem compatible_prob_one {p : DLaw ℕ} {a : ℝ≥0∞} (s : Revelation p a) (n : ℕ) :
    (iid (markedLaw s) n).prob {x | ¬Compatible s.cutoff (recordMap x) (valueMap x)}=0 :=
  prob_zero_of_point_zero _ _ (fun x hx=>incompatible_zero s x hx)

end
end Janson

