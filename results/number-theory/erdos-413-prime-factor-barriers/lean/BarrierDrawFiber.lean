import BarrierDrawLabels
import Mathlib.Data.Fintype.Perm
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def drawFromColors {J P : Type*} {k : J → ℕ} (t : P → Option J)
    (e : ∀ j, Fin (k j) ≃ {p : P // t p = some j}) : (Σ j, Fin (k j)) ↪ P where
  toFun s := (e s.1 s.2).val
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change (e i u).val = (e j v).val at h
    have H := (e i u).property
    rw [h, (e j v).property] at H
    have hji := Option.some.inj H
    subst j
    have he := (e i).injective (Subtype.ext h)
    subst v
    rfl

theorem drawFromColors_label {J P : Type*} {k : J → ℕ} (t : P → Option J)
    (e : ∀ j, Fin (k j) ≃ {p : P // t p = some j}) :
    drawLabel (drawFromColors t e) = t := by
  funext p
  cases h : t p with
  | none =>
    cases h' : drawLabel (drawFromColors t e) p with
    | none => rfl
    | some j =>
      obtain ⟨i,hi⟩ := (drawLabel_eq _ p j).mp h'
      have H := (e j i).property
      change (e j i).val = p at hi
      rw [hi, h] at H
      cases H
  | some j =>
    apply (drawLabel_eq _ p j).2
    exact ⟨(e j).symm ⟨p,h⟩, congrArg Subtype.val ((e j).apply_symm_apply ⟨p,h⟩)⟩

noncomputable def drawLabelFiberEquiv {J P : Type*} {k : J → ℕ} (t : P → Option J) :
    (∀ j, Fin (k j) ≃ {p : P // t p = some j}) ≃
      {a : (Σ j, Fin (k j)) ↪ P // drawLabel a = t} := by
  refine Equiv.ofBijective (fun e => ⟨drawFromColors t e, drawFromColors_label t e⟩) ?_
  constructor
  · intro e f h
    have H := congrArg Subtype.val h
    funext j
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact DFunLike.congr_fun H ⟨j,i⟩
  · rintro ⟨a,ha⟩
    subst t
    refine ⟨drawColorEquiv a, Subtype.ext ?_⟩
    apply Function.Embedding.ext
    rintro ⟨j,i⟩
    rfl

open scoped Classical in
theorem drawLabelFiber_card {J P : Type*} [Fintype J] [Fintype P]
    [DecidableEq J] {k : J → ℕ} (t : P → Option J) (ht : exactCounts t k) :
    Fintype.card {a : (Σ j, Fin (k j)) ↪ P // drawLabel a = t} =
      ∏ j, (k j).factorial := by
  classical
  rw [← Fintype.card_congr (drawLabelFiberEquiv t), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  have hc : Fintype.card {p : P // t p = some j} = k j := by
    simpa [Fintype.card_subtype] using ht j
  let e : {p : P // t p = some j} ≃ Fin (k j) := Fintype.equivFinOfCardEq hc
  let E : (Fin (k j) ≃ {p : P // t p = some j}) ≃ Equiv.Perm (Fin (k j)) :=
    Equiv.equivCongr (Equiv.refl _) e
  simpa [Fintype.card_perm] using Fintype.card_congr E

#print axioms drawLabelFiber_card
end OSP.Erdos413
