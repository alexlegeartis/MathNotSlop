import Path
open Set
namespace Branch
variable {Θ : Type*}
def childValues (present : Θ → ℕ → Bool) (weight : Θ → ℕ → ℝ)
    (H : Hist Θ) (Z : Node → ℝ) (v : Node) : Set ℝ :=
  {x | ∃ i, present (H v) i = true ∧ x = weight (H v) i + Z (v ++ [i])}

/-- The event-form recursion says exactly that every node's real mark is
the least upper bound of all present-child increments. This covers the
literal maximum in (54) and, more generally, unattained finite suprema. -/
theorem recursion_iff_lub (present : Θ → ℕ → Bool) (weight : Θ → ℕ → ℝ)
    (H : Hist Θ) (Z : Node → ℝ) :
    Recursion present weight H Z ↔
      ∀ v, IsLUB (childValues present weight H Z v) (Z v) := by
  constructor
  · intro h v
    refine ⟨?_,?_⟩
    · rintro x ⟨i,hi,rfl⟩
      by_contra! hlt
      exact (lt_irrefl (Z v)) ((h v (Z v)).2 ⟨i,hi,hlt⟩)
    · intro t ht
      by_contra! hlt
      obtain ⟨i,hi,hx⟩ := (h v t).1 hlt
      exact (not_lt_of_ge (ht ⟨i,hi,rfl⟩)) hx
  · intro h v t
    constructor
    · intro ht
      by_contra! H'
      have hU : t ∈ upperBounds (childValues present weight H Z v) := by
        rintro x ⟨i,hi,rfl⟩
        exact H' i hi
      exact (not_lt_of_ge ((h v).2 hU)) ht
    · rintro ⟨i,hi,ht⟩
      exact ht.trans_le ((h v).1 ⟨i,hi,rfl⟩)

/-- In particular, literal attained maxima satisfy the model. -/
theorem recursion_of_max (present : Θ → ℕ → Bool) (weight : Θ → ℕ → ℝ)
    (H : Hist Θ) (Z : Node → ℝ)
    (h : ∀ v, IsGreatest (childValues present weight H Z v) (Z v)) :
    Recursion present weight H Z :=
  (recursion_iff_lub present weight H Z).2 fun v => (h v).isLUB
end Branch
