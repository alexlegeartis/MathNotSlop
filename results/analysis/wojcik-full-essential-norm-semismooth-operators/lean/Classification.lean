import Witness

set_option linter.unusedSectionVars false
open Set
namespace Wojcik

section RealHilbert
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def normAttainingSpan (A : H →L[ℝ] E) : Submodule ℝ H :=
  Submodule.span ℝ {x : H | ‖x‖=1 ∧ ‖A x‖=‖A‖}

/-- Precisely the already-published Wójcik (2020), Theorem 2, p. 954,
not the full essential-norm question. Rank is cardinal dimension, not
Lean's finrank (which would incorrectly assign zero to infinite dimension). -/
def StrictGapLaw : Prop :=
  ∀ A : H →L[ℝ] E, 2≤Module.rank ℝ H → 2≤Module.rank ℝ E →
    essentialNorm A<‖A‖ → (SemiSmooth ℝ A ↔ Module.rank ℝ (normAttainingSpan A)≤2)

theorem real_hilbert_complete_classification
    (hStrict : StrictGapLaw (H:=H) (E:=E)) (hH : 2≤Module.rank ℝ H) (hE : 2≤Module.rank ℝ E)
    (A : H →L[ℝ] E) :
    SemiSmooth ℝ A ↔ A=0 ∨ (essentialNorm A<‖A‖ ∧ Module.rank ℝ (normAttainingSpan A)≤2) := by
  constructor
  · intro hs
    by_cases h : essentialNorm A=‖A‖
    · exact Or.inl ((full_essential_semismooth_iff_zero A h).mp hs)
    · have hlt : essentialNorm A<‖A‖ := lt_of_le_of_ne (essentialNorm_le_norm A) h
      exact Or.inr ⟨hlt,(hStrict A hH hE hlt).mp hs⟩
  · rintro (rfl|⟨hlt,hrank⟩)
    · exact zero_semismooth ℝ
    · exact (hStrict A hH hE hlt).mpr hrank

end RealHilbert
end Wojcik

