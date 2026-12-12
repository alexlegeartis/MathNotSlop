import Mathlib.Data.Finset.Card

namespace OSP.LonelyRunner

def clearMask (u v : Nat) : Nat := u ^^^ (u &&& v)

theorem clearBit (u v j : Nat) :
    (clearMask u v).testBit j = (u.testBit j && !(v.testBit j)) := by
  simp only [clearMask, Nat.testBit_xor, Nat.testBit_and]
  cases u.testBit j <;> cases v.testBit j <;> decide

def searchPacked (row : Nat → Array Nat) : Nat → Nat → Bool
  | k, u =>
    if u = 0 then true else
    match k with
    | 0 => false
    | n + 1 => (row u.log2).any (fun v => searchPacked row n (clearMask u v))

def coversBits (avail : Array Nat) (k u : Nat) : Prop :=
  ∃ vs : List Nat, vs.length ≤ k ∧ (∀ v ∈ vs, v ∈ avail) ∧
  ∀ j, u.testBit j = true → ∃ v ∈ vs, v.testBit j = true

theorem packed_complete (avail : Array Nat) (row : Nat → Array Nat)
    (hrow : ∀ i v, v ∈ avail → v.testBit i = true → v ∈ row i)
    (k u : Nat) : coversBits avail k u → searchPacked row k u = true := by
  induction k generalizing u with
  | zero =>
    rintro ⟨vs,hsize,_,hc⟩
    by_cases hu : u = 0
    · simp [searchPacked,hu]
    · have hnil : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨v,hv,_⟩ := hc u.log2 (Nat.testBit_log2 hu)
      simp [hnil] at hv
  | succ k ih =>
    rintro ⟨vs,hsize,havail,hc⟩
    by_cases hu : u = 0
    · simp [searchPacked,hu]
    · obtain ⟨v,hv,hselected⟩ := hc u.log2 (Nat.testBit_log2 hu)
      simp only [searchPacked, hu, ↓reduceIte, Array.any_eq_true]
      obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (hrow _ _ (havail _ hv) hselected)
      refine ⟨i,hi,?_⟩
      rw [he]
      apply ih
      refine ⟨vs.erase v, ?_, ?_, ?_⟩
      · have := List.length_erase_of_mem hv
        have hne : vs ≠ [] := by intro e; simp [e] at hv
        have := List.length_pos_iff.mpr hne
        omega
      · intro w hw
        exact havail _ (List.erase_sublist.subset hw)
      · intro j hj
        have hbit := Bool.and_eq_true_iff.mp ((clearBit u v j) ▸ hj)
        obtain ⟨w,hw,hgood⟩ := hc j hbit.1
        refine ⟨w, (List.mem_erase_of_ne ?_).mpr hw, hgood⟩
        intro he
        subst w
        simp [hgood] at hbit

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.packed_complete
