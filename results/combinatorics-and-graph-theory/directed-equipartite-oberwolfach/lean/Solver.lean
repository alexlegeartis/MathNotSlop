import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace Oberwolfach
theorem solve_affine {t : ℕ} [Fact t.Prime] (a b d e x y : ZMod t)
    (h : a*e-d*b ≠ 0) :
    ∃! q : ZMod t × ZMod t, x = a*q.1 + b*q.2 ∧ y = d*(q.1+1) + e*q.2 := by
  let j := (x*e-(y-d)*b)/(a*e-d*b)
  let c := (a*(y-d)-d*x)/(a*e-d*b)
  refine ⟨(j,c),?_,?_⟩
  · change x = a*j + b*c ∧ y = d*(j+1) + e*c
    constructor
    · unfold j c
      field_simp [h] <;> ring
    · have H : d*j + e*c = y-d := by
        unfold j c
        calc
          _ = (d*(x*e-(y-d)*b)+e*(a*(y-d)-d*x))/(a*e-d*b) := by ring
          _ = ((y-d)*(a*e-d*b))/(a*e-d*b) := by congr 1; ring
          _ = y-d := mul_div_cancel_right₀ _ h
      rw [mul_add,mul_one]
      calc y = (y-d)+d := by ring
           _ = (d*j+e*c)+d := by rw [H]
           _ = d*j+d+e*c := by ring
  · rintro ⟨i,k⟩ ⟨h₁,h₂⟩
    change x = a*i + b*k at h₁
    change y = d*(i+1) + e*k at h₂
    apply Prod.ext
    · change i = j
      apply (eq_div_iff h).mpr
      rw [h₁,h₂]; ring
    · change k = c
      apply (eq_div_iff h).mpr
      rw [h₁,h₂]; ring
end Oberwolfach
