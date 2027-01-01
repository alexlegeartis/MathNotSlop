import Scope
import Periodic
import ComponentBound
namespace FA

/-- Unconditional full literal family, including finiteness of every fibre and
attainment of its exact maximum. Both earlier MS inputs are proved in this project. -/
theorem literal_family_A (r : ℕ) :
    pattern r≠[] ∧ (∀ v : Var r,Sum.inr v∈pattern r) ∧ PatternDegree (pattern r) (2^r+1) :=
  literal_family ms_bound_proved ms_shape_proved r

theorem family_A (r : ℕ) (hr : 1≤r) :
    ∃ P : Pattern (Var r),P≠[] ∧ (∀ v : Var r,Sum.inr v∈P) ∧ PatternDegree P (2^r+1) :=
  family ms_bound_proved ms_shape_proved r hr

/-- Literal Freydenberger Question 6 over the three-letter alphabet. -/
theorem freydenberger_A :
    ∃ P : Pattern (Var 2),P≠[] ∧ (∀ v : Var 2,Sum.inr v∈P) ∧
      ∃ k : ℕ,PatternDegree P k ∧ (∀ m n : ℕ,k≠2^m*3^n) :=
  freydenberger ms_bound_proved ms_shape_proved

end FA
