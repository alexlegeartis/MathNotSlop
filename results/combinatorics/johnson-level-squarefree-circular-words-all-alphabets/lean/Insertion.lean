import Safety
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic

noncomputable section
open List Finset
namespace Johnson

-- The derived Boolean equality on sums is lawful when both summands are.
instance lawfulSumBEq {A B : Type*} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B] :
    LawfulBEq (A⊕B) where
  rfl {a} := by
    cases a with
    | inl a => change (a==a)=true; simp
    | inr b => change (b==b)=true; simp
  eq_of_beq {a b} h := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change (a==b)=true at h
        exact congrArg Sum.inl (eq_of_beq h)
      | inr b => change false=true at h; contradiction
    | inr a =>
      cases b with
      | inl b => change false=true at h; contradiction
      | inr b =>
        change (a==b)=true at h
        exact congrArg Sum.inr (eq_of_beq h)

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]

-- Insert each d into the first c d distinct gaps, in the chosen finite-set order.
def prescribedGap (c : β→ℕ) (i : ℕ) : List β :=
  (Finset.univ.filter fun d=>i<c d).toList

theorem prescribed_nodup (c : β→ℕ) (i : ℕ) :
    (prescribedGap c i).Nodup := Finset.nodup_toList _

theorem prescribed_mem (c : β→ℕ) (i : ℕ) (d : β) :
    d∈prescribedGap c i ↔ i<c d := by
  simp [prescribedGap]

theorem prescribed_count (c : β→ℕ) (i : ℕ) (d : β) :
    (prescribedGap c i).count d=if i<c d then 1 else 0 := by
  rw [(prescribed_nodup c i).count]
  simp only [prescribed_mem]

theorem old_absent_new (g : List β) (a : α) :
    (g.map Sum.inr : List (α⊕β)).count (Sum.inl a)=0 := by
  apply List.count_eq_zero_of_not_mem
  simp

theorem weave_old_count (gap : ℕ→List β) (v : List α) (i : ℕ) (a : α) :
    (weave gap v i).count (Sum.inl a)=v.count a := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    simp [weave,List.count_cons,List.count_append,old_absent_new,ih]

theorem weave_new_count (c : β→ℕ) (v : List α) (i : ℕ) (d : β) :
    (weave (prescribedGap c) v i).count (Sum.inr d)=min v.length (c d-i) := by
  induction v generalizing i with
  | nil => simp [weave]
  | cons a v ih =>
    simp only [weave,List.count_cons,List.count_append,List.length_cons]
    have ih' := ih (i+1)
    rw [List.count_map_of_injective _ _ (by intro x y e; exact Sum.inr.inj e), prescribed_count,ih']
    by_cases h : i<c d <;> simp [h] <;> omega

theorem gap_insertion (v : List α) (hv : CSF v) (hn : v≠[]) (c : β→ℕ)
    (hc : ∀ d,c d≤v.length) :
    ∃ w : List (α⊕β), CSF w ∧ project w=v ∧
       (∀ a,w.count (Sum.inl a)=v.count a) ∧ (∀ d,w.count (Sum.inr d)=c d) := by
  let w := weave (prescribedGap c) v 0
  refine ⟨w,weave_csf _ (prescribed_nodup c) _ _ hv,weave_project _ _ _,?_ ,?_⟩
  · intro a; exact weave_old_count _ _ _ a
  · intro d
    unfold w
    rw [weave_new_count,Nat.sub_zero,min_eq_right (hc d)]

end Johnson
