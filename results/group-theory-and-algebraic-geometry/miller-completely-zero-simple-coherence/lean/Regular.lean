import Model
import Mathlib.Algebra.Group.Opposite

namespace Miller
universe u v
variable {M : Type u} [Monoid M]

/-- Intrinsic two-sided row facts: regularity and return from every
nonzero translate of a non-top point. A regular Rees matrix over a group
satisfies these, including the case where no identity is newly adjoined. -/
structure BiRow (M : Type u) [Monoid M] where
  zero : M
  zero_mul : ∀ t : M,zero*t=zero
  mul_zero : ∀ t : M,t*zero=zero
  newTop : Prop
  no_top : newTop → ∀ a t : M,a≠1 → a*t≠1
  regular : ∀ a : M,∃ b : M,a*b*a=a
  reverseR : ∀ a t : M,¬(newTop ∧ a=1) → a*t≠zero →
    ∃ c : M,(a*t)*c=a
  reverseL : ∀ a t : M,¬(newTop ∧ a=1) → t*a≠zero →
    ∃ c : M,c*(t*a)=a

def BiRow.rightShape (D : BiRow M) : Shape M where
  zero := D.zero
  zero_mul := D.zero_mul
  mul_zero := D.mul_zero
  newTop := D.newTop
  no_top := D.no_top
  local_idemp := by
    intro hn a ha
    obtain ⟨b,hb⟩ := D.regular a
    refine ⟨b*a,?_,?_,?_⟩
    · by_cases H : b=1
      · simpa [H] using ha
      · exact D.no_top hn b a H
    · calc
        (b*a)*(b*a) = b*(a*b*a) := by simp [mul_assoc]
        _ = b*a := by rw [hb]
    · rw [←mul_assoc,hb]
  reverse := D.reverseR
  idempotent_gen := by
    intro a
    obtain ⟨b,hb⟩ := D.regular a
    refine ⟨a*b,?_,⟨b,rfl⟩,⟨a,hb⟩⟩
    calc
      (a*b)*(a*b) = (a*b*a)*b := by simp [mul_assoc]
      _ = a*b := by rw [hb]

open MulOpposite

def BiRow.opposite (D : BiRow M) : BiRow Mᵐᵒᵖ where
  zero := op D.zero
  zero_mul := by intro t; apply unop_injective; exact D.mul_zero (unop t)
  mul_zero := by intro t; apply unop_injective; exact D.zero_mul (unop t)
  newTop := D.newTop
  no_top := by
    intro hl a t ha he
    have hu : unop a≠1 := fun hh=>ha (unop_injective hh)
    have ht : unop t*unop a=1 := congrArg unop he
    by_cases H : unop t=1
    · rw [H,one_mul] at ht
      exact hu ht
    · exact D.no_top hl _ _ H ht
  regular := by
    intro a
    obtain ⟨b,hb⟩ := D.regular (unop a)
    refine ⟨op b,unop_injective ?_⟩
    change unop a*(b*unop a)=unop a
    rw [←mul_assoc,hb]
  reverseR := by
    intro a t ha ht
    have ha' : ¬(D.newTop ∧ unop a=1) := by
      rintro ⟨h,h'⟩; exact ha ⟨h,unop_injective h'⟩
    have ht' : unop t*unop a≠D.zero := fun h=>ht (unop_injective h)
    obtain ⟨c,hc⟩ := D.reverseL (unop a) (unop t) ha' ht'
    exact ⟨op c,unop_injective hc⟩
  reverseL := by
    intro a t ha ht
    have ha' : ¬(D.newTop ∧ unop a=1) := by
      rintro ⟨h,h'⟩; exact ha ⟨h,unop_injective h'⟩
    have ht' : unop a*unop t≠D.zero := fun h=>ht (unop_injective h)
    obtain ⟨c,hc⟩ := D.reverseR (unop a) (unop t) ha' ht'
    exact ⟨op c,unop_injective hc⟩

end Miller
