import Mathlib.Tactic.Choose
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Set.Finite.Lattice
open Set
namespace Fair
variable {T A I J : Type*} [Finite I] [Finite J]
theorem select (probe : I → T → A) (other : J → T → A)
    (allowed : Set T) (inf : allowed.Infinite) (inj : ∀ i, InjOn (probe i) allowed) :
    ∃ t : ℕ → T, (∀ n, t n ∈ allowed) ∧
      ∀ n m : ℕ, m < n → ∀ i j, probe i (t n) ≠ other j (t m) := by
  classical
  have pick (F : Set A) (hf : F.Finite) :
      ∃ x ∈ allowed, ∀ i, probe i x ∉ F := by
    by_contra! h
    apply inf
    have H (i : I) : (allowed ∩ probe i ⁻¹' F).Finite :=
      Finite.of_finite_image (hf.subset (image_subset_iff.mpr inter_subset_right))
        ((inj i).mono inter_subset_left)
    apply (finite_iUnion H).subset
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  choose t ht avoid using pick
  let S : ℕ → {F : Set A // F.Finite} := Nat.rec (motive:=fun _ => {F : Set A // F.Finite}) ⟨∅,finite_empty⟩
    (fun _ s => ⟨s.val ∪ range (fun j => other j (t s.val s.property)),
      s.property.union (finite_range _)⟩)
  have mono : Monotone (fun n => (S n).val) :=
    monotone_nat_of_le_succ (fun _ => subset_union_left)
  refine ⟨fun n => t (S n).val (S n).property,fun n => ht _ _,?_⟩
  intro n m h i j e
  apply avoid (S n).val (S n).property i
  rw [e]
  apply mono (show m+1 ≤ n from h)
  exact Or.inr ⟨j,rfl⟩
end Fair
