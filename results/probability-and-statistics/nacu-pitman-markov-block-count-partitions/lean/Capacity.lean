import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Fintype.EquivFin
open scoped ENNReal
open Finset
namespace EPPF
noncomputable section
open scoped Classical
def Valid (l : List ℕ) (f : Fin l.length → Option ℕ) :=
  (∀ j, f j = none → l[j] = 0) ∧
  (∀ i j a, f i = some a → f j = some a → i = j)
def term (w : ℕ → ℝ≥0∞) (d : ℝ≥0∞) (l : List ℕ) (f : Fin l.length → Option ℕ) :=
  if Valid l f then ∏ j, (match f j with | none => d | some a => w a ^ (l[j]+1)) else 0
def capacity (w : ℕ → ℝ≥0∞) (r : ℕ) := ∀ i < r, 0 < w i
def nonsing (l : List ℕ) := (univ.filter fun j : Fin l.length => 0 < l[j]).card

theorem feasible (w : ℕ → ℝ≥0∞) (hw : Antitone w) (d : ℝ≥0∞) (l : List ℕ) :
    (∃ f, 0 < term w d l f) ↔ capacity w l.length ∨ (0 < d ∧ capacity w (nonsing l)) := by
  let S := univ.filter fun j : Fin l.length => 0 < l[j]
  constructor
  · rintro ⟨f,hf⟩
    unfold term at hf
    split at hf
    · rename_i hv
      have nz := Finset.prod_ne_zero_iff.mp hf.ne'
      have cap (T : Finset (Fin l.length)) (ht : ∀ j ∈ T, f j ≠ none) :
          capacity w T.card := by
        have ex (j : ↥T) : ∃ a, f j.val = some a := by
          cases he : f j.val with
          | none => exact False.elim (ht _ j.property he)
          | some a => exact ⟨a,rfl⟩
        choose g hg using ex
        have inj : Function.Injective g := by
          intro i j e
          exact Subtype.ext (hv.2 _ _ _ (hg i) (by rw [hg j,e]))
        intro i hi
        by_contra hh
        have lt (j : ↥T) : g j < i := by
          by_contra! hj
          have eq : w (g j) = 0 := le_antisymm ((hw hj).trans (le_of_not_gt hh)) bot_le
          have h := nz j.val (mem_univ _)
          simp [hg j,eq] at h
        have b := Fintype.card_le_of_injective (fun j : ↥T => (⟨g j,lt j⟩ : Fin i))
          (fun _ _ e => inj (congrArg Fin.val e))
        exact (not_le_of_gt hi) (by simpa using b)
      by_cases hd : 0 < d
      · right
        refine ⟨hd,cap S ?_⟩
        intro j hj h
        exact (Nat.ne_of_gt (mem_filter.mp hj).2) (hv.1 j h)
      · left
        have he : d = 0 := le_antisymm (le_of_not_gt hd) bot_le
        have a := cap univ (by
          intro j _ h
          have z := nz j (mem_univ _)
          simp [h,he] at z)
        simpa using a
    · exact False.elim (lt_irrefl _ hf)
  · intro h
    have fill (T : Finset (Fin l.length)) (ht : capacity w T.card)
        (outside : ∀ j, j ∉ T → l[j] = 0 ∧ 0 < d) :
        ∃ f, 0 < term w d l f := by
      let f := fun j => if hj : j ∈ T then some (T.equivFin ⟨j,hj⟩).val else none
      have hv : Valid l f := by
        constructor
        · intro j hj
          by_cases h : j ∈ T
          · simp [f,h] at hj
          · exact (outside j h).1
        · intro i j a hi hj
          by_cases h1 : i ∈ T
          · by_cases h2 : j ∈ T
            · simp only [f,dif_pos h1,dif_pos h2,Option.some.injEq] at hi hj
              exact congrArg Subtype.val (T.equivFin.injective (Fin.ext (hi.trans hj.symm)))
            · simp [f,h2] at hj
          · simp [f,h1] at hi
      refine ⟨f,?_⟩
      rw [term,if_pos hv]
      apply pos_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      by_cases hj : j ∈ T
      · simp only [f,dif_pos hj]
        exact pow_ne_zero _ (ht _ (T.equivFin ⟨j,hj⟩).isLt).ne'
      · simp only [f,dif_neg hj]
        exact (outside j hj).2.ne'
    rcases h with h|⟨hd,h⟩
    · exact fill univ (by simpa using h) (by simp)
    · refine fill S h ?_
      intro j hj
      exact ⟨Nat.eq_zero_of_not_pos (fun hp => hj (mem_filter.mpr ⟨mem_univ _,hp⟩)),hd⟩
end
end EPPF
