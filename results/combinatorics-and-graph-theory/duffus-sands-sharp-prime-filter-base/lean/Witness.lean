import Shape
import Mathlib.Tactic.DeriveFintype
noncomputable section
open Finset
open scoped Classical
namespace DS
inductive Fan (m k : ℕ) where
  | low (i : Fin m)
  | high (i : Fin k)
deriving Fintype, DecidableEq
namespace Fan
variable {m k : ℕ}
def rel : Fan m k → Fan m k → Prop
  | low i, low j => i=j
  | low _, high _ => True
  | high _, low _ => False
  | high i, high j => i ≤ j
instance : PartialOrder (Fan m k) where
  le := rel
  le_refl := by intro x; cases x <;> simp [rel]
  le_trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [rel] <;> grind
  le_antisymm := by
    intro x y
    cases x <;> cases y <;> simp [rel] <;> grind
lemma count (m k : ℕ) : Fintype.card (Fan m k) = m+k := by
  let e : Fan m k ≃ (Fin m ⊕ Fin k) :=
    { toFun := fun x => match x with | low i => Sum.inl i | high j => Sum.inr j
      invFun := Sum.elim low high
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
lemma low_min (i : Fin m) : low i ∈ mins (Fan m k) := by
  rw [mem_mins]
  rintro (j|j) hj
  · exact congrArg low (show j=i from hj)
  · exact False.elim hj
lemma high_rest (hm : 0 < m) (i : Fin k) : high i ∈ rest (Fan m k) := by
  rw [mem_rest,mem_mins]
  intro h
  have e := h (low ⟨0,hm⟩) trivial
  cases e
lemma count_min (hm : 0 < m) (k : ℕ) : t (Fan m k) = m := by
  have e : mins (Fan m k) = univ.image (low : Fin m → Fan m k) := by
    ext x
    cases x with
    | low i => exact iff_of_true (low_min i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    | high i => simp [show high i ∉ mins (Fan m k) from mem_rest.mp (high_rest hm i)]
  unfold t
  rw [e,card_image_of_injective _ (by intro i j h; exact low.inj h),card_univ,Fintype.card_fin]
lemma count_rest (hm : 0 < m) (k : ℕ) : r (Fan m k) = k := by
  have hh := parts_card (α:=Fan m k)
  rw [count_min hm,count] at hh
  omega
lemma chain (m k : ℕ) : ChainRest (Fan m k) := by
  rintro (i|i) hi (j|j) hj
  · exact ((mem_rest.mp hi) (low_min i)).elim
  · exact ((mem_rest.mp hi) (low_min i)).elim
  · exact ((mem_rest.mp hj) (low_min j)).elim
  · exact le_total i j
lemma full (hm : 0 < m) (k : ℕ) : FullPred (Fan m k) := by
  intro b hb
  refine Finset.Subset.antisymm (pred_sub b) ?_
  intro a ha
  refine (pred_iff hb).mpr ⟨ha,?_⟩
  cases a with
  | high i => exact ((mem_rest.mp (high_rest hm i)) ha).elim
  | low i =>
    cases b with
    | low j => exact ((mem_rest.mp hb) (low_min j)).elim
    | high j => exact lt_of_le_not_ge (show low i ≤ (high j : Fan m k) from trivial) (fun h => h)
end Fan
end DS
