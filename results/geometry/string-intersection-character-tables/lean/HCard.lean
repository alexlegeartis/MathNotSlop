import MatrixBase
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card
namespace StringIP
open Matrix
lemma card_H : Nat.card H = 1092 := by
  classical
  let D : GeneralLinearGroup (Fin 2) F →* Fˣ := GeneralLinearGroup.det
  have sur : Function.Surjective D := GeneralLinearGroup.det_surjective
  have qcard : Nat.card (GeneralLinearGroup (Fin 2) F ⧸ D.ker) = 12 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective D sur).toEquiv,
      Nat.card_eq_fintype_card,Fintype.card_units]
    change Fintype.card (ZMod 13) - 1 = 12
    norm_num [ZMod.card]
  let toK : SL → D.ker := fun g => ⟨SpecialLinearGroup.toGL g,
    show D (SpecialLinearGroup.toGL g) = 1 from Units.ext g.property⟩
  have bij : Function.Bijective toK := by
    constructor
    · intro x y h
      exact SpecialLinearGroup.toGL_injective (congrArg Subtype.val h)
    · intro g
      have hd : D g.val = 1 := g.property
      have he : (g.val.val : Raw).det = 1 := congrArg Units.val hd
      refine ⟨⟨g.val.val,he⟩,?_⟩
      apply Subtype.ext
      apply Units.ext
      rfl
  have ec : Nat.card SL = Nat.card D.ker := Nat.card_congr (Equiv.ofBijective toK bij)
  have gl : Nat.card (GeneralLinearGroup (Fin 2) F) = 26208 := by
    rw [Matrix.card_GL_field,Fin.prod_univ_two]
    norm_num [F,ZMod.card]
  have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup D.ker
  rw [gl,qcard,← ec] at hh
  have cs : (Subgroup.center SL : Set SL) = {1,-1} := by
    ext g
    change g ∈ Subgroup.center SL ↔ g = 1 ∨ g = -1
    rw [center_raw]
    constructor
    · rintro (h|h)
      · left; apply Subtype.ext; simpa using h
      · right; apply Subtype.ext; simpa using h
    · rintro (rfl|rfl) <;> simp
  have ne : (1:SL) ≠ -1 := by
    intro h
    have he := congrArg (fun g : SL => (g:Raw) 0 0) h
    have hn : (1:F) ≠ -1 := by decide
    apply hn
    simpa using he
  have hc : Nat.card (Subgroup.center SL) = 2 := by
    change Nat.card ↥(Subgroup.center SL : Set SL) = 2
    rw [Nat.card_coe_set_eq,cs,Set.ncard_pair ne]
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center SL)
  change Nat.card SL = Nat.card H * Nat.card (Subgroup.center SL) at hq
  rw [hc] at hq
  rw [hq] at hh
  omega
end StringIP
