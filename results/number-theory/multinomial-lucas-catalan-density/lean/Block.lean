import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
open Finset
lemma residue_bound (X R : ℕ) (hR : 0 < R) (D : Finset ℕ) :
    ((range X).filter fun n => n % R ∈ D).card ≤ (X/R+1)*D.card := by
  let f : ℕ → ℕ × ℕ := fun n => (n/R,n%R)
  have hi : Function.Injective f := by
    intro n m h
    have q : n/R = m/R := congrArg Prod.fst h
    have r : n%R = m%R := congrArg Prod.snd h
    have e := Nat.mod_add_div n R
    rw [q,r,Nat.mod_add_div] at e
    exact e.symm
  have hs : ((range X).filter fun n => n%R ∈ D).image f ⊆
      (range (X/R+1)) ×ˢ D := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hd⟩ := mem_filter.mp hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hx).le)), hd⟩
  simpa only [card_image_of_injective _ hi,card_product,card_range] using card_le_card hs

lemma shifted_multiple_bound (X R : ℕ) (hR : 0 < R) :
    ((range X).filter fun n => R ∣ n+1).card ≤ X/R := by
  let A := (range X).filter fun n => R ∣ n+1
  have hs : A ⊆ (range (X/R)).image (fun k => R*(k+1)-1) := by
    intro n hn
    obtain ⟨hx,k,hk⟩ := mem_filter.mp hn
    cases k with
    | zero => simp at hk
    | succ k =>
      have he : k+1 ≤ X/R := (Nat.le_div_iff_mul_le hR).mpr (by
        rw [Nat.mul_comm,← hk]; exact mem_range.mp hx)
      exact mem_image.mpr ⟨k,mem_range.mpr he,by rw [← hk,Nat.add_sub_cancel]⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)
