import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Real.Pointwise
namespace KMP
open Set
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Operator := E →L[ℝ] E
abbrev Dual := E →L[ℝ] ℝ

def Norming (x:E) (f:Dual E) : Prop := ‖x‖=1 ∧ ‖f‖=1 ∧ f x=1

def numVals (A:Operator E) : Set ℝ :=
  {t | ∃ x:E, ∃ f:Dual E, Norming E x f ∧ t=|f (A x)|}
def numericalRadius (A:Operator E) : ℝ := sSup (numVals E A)

/-- Literal zero numerical radius, represented as common kernels of norming-pair
evaluations. This definition makes no structural inference about isometries. -/
def Z : Submodule ℝ (Operator E) where
  carrier := {A | ∀ x f, Norming E x f → f (A x)=0}
  zero_mem' := by intro x f h; simp
  add_mem' := by
    intro A B hA hB x f hf
    change f (A x+B x)=0
    rw [map_add,hA x f hf,hB x f hf,add_zero]
  smul_mem' := by
    intro c A hA x f hf
    change f (c • A x)=0
    rw [map_smul,hA x f hf,smul_zero]

lemma mem_Z (A:Operator E) : A∈Z E ↔ ∀ x f, Norming E x f → f (A x)=0 := Iff.rfl

lemma numVals_bound (A:Operator E) : BddAbove (numVals E A) := by
  refine ⟨‖A‖,?_⟩
  rintro t ⟨x,f,⟨hx,hf,_⟩,rfl⟩
  calc
    |f (A x)| = ‖f (A x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖A x‖ := f.le_opNorm _
    _ = ‖A x‖ := by rw [hf,one_mul]
    _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [hx,mul_one]

theorem numerical_zero (A:Operator E) : numericalRadius E A=0 ↔ A∈Z E := by
  constructor
  · intro h
    intro x f hf
    have H := le_csSup (numVals_bound E A) (show |f (A x)|∈numVals E A from ⟨x,f,hf,rfl⟩)
    change |f (A x)|≤numericalRadius E A at H
    rw [h] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  · intro h
    have hs : numVals E A ⊆ {0} := by
      rintro t ⟨x,f,hf,rfl⟩
      simp [(mem_Z E A).mp h x f hf]
    by_cases hn : (numVals E A).Nonempty
    · obtain ⟨t,ht⟩ := hn
      have ht0 : t=0 := hs ht
      have he : numVals E A={0} := by
        apply Set.Subset.antisymm hs
        intro a ha
        have ha0 : a=0 := ha
        rw [ha0,← ht0]
        exact ht
      simp [numericalRadius,he]
    · have he : numVals E A=∅ := Set.not_nonempty_iff_eq_empty.mp hn
      simp [numericalRadius,he,Real.sSup_empty]

variable [FiniteDimensional ℝ E]
abbrev zdim := Module.finrank ℝ (Z E)

end
end KMP
