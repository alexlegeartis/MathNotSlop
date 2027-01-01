import PathCount
import History
import Mathlib.Data.Finset.Sum
open Finset
namespace EPPF
def sampleKey (s : ℕ → Option ℕ) (i : ℕ) : ℕ ⊕ ℕ :=
  match s i with
  | some a => Sum.inl a
  | none => Sum.inr i
lemma sampleKey_eq (s : ℕ → Option ℕ) {n : ℕ} (i j : Fin n) :
    sampleKey s i = sampleKey s j ↔ i = j ∨ ∃ a, s i = some a ∧ s j = some a := by
  by_cases h : i = j
  · subst j; simp
  have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
  cases a : s i <;> cases b : s j <;> simp [sampleKey,a,b,h,hn,eq_comm]
lemma cylinder_blocks (s : ℕ → Option ℕ) {n k : ℕ} {f : Fin n → Fin k}
    (hf : canonical f)
    (hm : ∀ i j, f i = f j ↔ i = j ∨ ∃ a, s i = some a ∧ s j = some a) :
    blocksSeen s n = k := by
  choose rep hr using hf.1
  let g := fun j : Fin k => sampleKey s (rep j)
  have inj : Function.Injective g := by
    intro i j e
    have he := (hm _ _).mpr ((sampleKey_eq s (rep i) (rep j)).mp e)
    simpa only [hr] using he
  have lift (i : Fin n) : g (f i) = sampleKey s i :=
    (sampleKey_eq s (rep (f i)) i).mpr ((hm _ _).mp (hr _))
  have im : univ.image g = (atomSeen s n).disjSum (dustSeen s n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      unfold g sampleKey
      cases he : s (rep j) with
      | none => exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr (rep j).isLt,he⟩)
      | some a => exact inl_mem_disjSum.mpr ((atom_mem s n a).mpr ⟨_,(rep j).isLt,he⟩)
    · intro hx
      cases x with
      | inl a =>
        obtain ⟨i,hi,e⟩ := (atom_mem s n a).mp (inl_mem_disjSum.mp hx)
        exact mem_image.mpr ⟨f ⟨i,hi⟩,mem_univ _,(lift ⟨i,hi⟩).trans (by simp [sampleKey,e])⟩
      | inr i =>
        obtain ⟨hi,e⟩ := mem_filter.mp (inr_mem_disjSum.mp hx)
        let j : Fin n := ⟨i,mem_range.mp hi⟩
        exact mem_image.mpr ⟨f j,mem_univ _,(lift j).trans (by simp [sampleKey,j,e])⟩
  rw [blocksSeen,← card_disjSum,← im,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
end EPPF
