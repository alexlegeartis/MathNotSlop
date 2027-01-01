import Base
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.Card
open scoped BigOperators
namespace SP
noncomputable section

lemma part_value_le (p : Part) (i : ℕ) : p.val i ≤ size p := by
  classical
  by_cases h : i ∈ p.val.support
  · exact Finset.single_le_sum (fun j hj=>Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.mp h]; exact Nat.zero_le _
lemma part_support_lt (p : Part) {i : ℕ} (hi : i ∈ p.val.support) : i < size p := by
  have hsub : Finset.range (i+1) ⊆ p.val.support := by
    intro j hj
    have H := p.property.1 (show j ≤ i by simpa [Finset.mem_range] using hj)
    exact Finsupp.mem_support_iff.mpr (by
      have hp := Finsupp.mem_support_iff.mp hi; omega)
  have hc : p.val.support.card ≤ size p := by
    unfold size
    calc
      _ = ∑ _j ∈ p.val.support,(1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj=>by have hp := Finsupp.mem_support_iff.mp hj; omega
  have hh := (Finset.card_le_card hsub).trans hc
  simp at hh
  omega
lemma part_zero_after (p : Part) {i : ℕ} (hi : size p ≤ i) : p.val i=0 := by
  by_contra h
  exact (Nat.not_lt_of_ge hi) (part_support_lt p (Finsupp.mem_support_iff.mpr h))
def partEmb (n : ℕ) (p : Parts n) : Fin n→Fin (n+1) := fun i =>
  ⟨p.val.val i,by have h:=part_value_le p.val i; rw [p.property] at h; omega⟩
lemma partEmb_inj (n : ℕ) : Function.Injective (partEmb n) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  ext i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
  · rw [part_zero_after a.val (by rw [a.property]; omega),part_zero_after b.val (by rw [b.property]; omega)]
instance partsFinite (n : ℕ) : Finite (Parts n) :=
  Finite.of_injective _ (partEmb_inj n)
lemma add_first_concave (p : Part) : Concave (p.val+Finsupp.single 0 1) := by
  classical
  constructor
  · intro i j hij
    change p.val j+(Finsupp.single 0 1 : ℕ→₀ℕ) j ≤ p.val i+(Finsupp.single 0 1 : ℕ→₀ℕ) i
    by_cases h : j=0
    · have hi : i=0 := by omega
      simp [h,hi]
    · simp [Finsupp.single_apply,h]
      exact (p.property.1 hij).trans (Nat.le_add_right _ _)
  · intro i j k hij hjk
    have hj : j ≠ 0 := by omega
    have hk : k ≠ 0 := by omega
    simp only [Finsupp.add_apply,Finsupp.single_apply,if_neg (Ne.symm hj),if_neg (Ne.symm hk),add_zero]
    have H := p.property.2 i j k hij hjk
    exact H.trans_le (by gcongr; exact Nat.le_add_right _ _)
def addFirst (p : Part) : Part := ⟨p.val+Finsupp.single 0 1,add_first_concave p⟩
lemma size_addFirst (p : Part) : size (addFirst p)=size p+1 := by
  change (p.val+Finsupp.single 0 1).sum (fun _ x=>x)=p.val.sum (fun _ x=>x)+1
  rw [Finsupp.sum_add_index' (h:=fun _ x=>x) (fun _=>rfl) (fun _ _ _=>rfl),
    Finsupp.sum_single_index (by rfl)]
def firstEmb (n : ℕ) (p : Parts n) : Parts (n+1) :=
  ⟨addFirst p.val,by rw [size_addFirst,p.property]⟩
lemma firstEmb_inj (n : ℕ) : Function.Injective (firstEmb n) := by
  intro a b h
  apply Subtype.ext; apply Subtype.ext
  have H := congrArg (fun p : Parts (n+1)=>p.val.val) h
  exact add_right_cancel H
lemma pc_succ (n : ℕ) : pc n ≤ pc (n+1) := Nat.card_le_card_of_injective _ (firstEmb_inj n)
lemma pc_mono : Monotone pc := monotone_nat_of_le_succ pc_succ
lemma pc_zero_pos : 0 < pc 0 := by
  have h : Concave (0:ℕ→₀ℕ) := by
    constructor
    · exact antitone_const
    · intro i j k hij hjk; simp; omega
  let p : Parts 0 := ⟨⟨0,h⟩,by simp [size]⟩
  letI : Nonempty (Parts 0) := ⟨p⟩
  exact Nat.card_pos
lemma pc_pos (n : ℕ) : 0 < pc n := pc_zero_pos.trans_le (pc_mono (Nat.zero_le _))
end
end SP
