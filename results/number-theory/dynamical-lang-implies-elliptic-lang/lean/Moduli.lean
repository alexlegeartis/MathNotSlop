import LocalDisc
import Mathlib.Tactic.NormNum

namespace DynamicalLang
set_option linter.unusedSectionVars false

section
variable {K : Type*} [Field K] [CharZero K]

def jOf (a b : K) := (1728:K) * (4*a^3)/(4*a^3+27*b^2)
def referenceT (j : K) := j/(j-1728)
def refA (j : K) := -3 * referenceT j
def refB (j : K) := -2 * referenceT j

theorem reference_nonzero (j : K) (h0 : j ≠ 0) (h1 : j ≠ 1728) :
    4*(refA j)^3+27*(refB j)^2 ≠ 0 := by
  let t := referenceT j
  have ht : t ≠ 0 := div_ne_zero h0 (sub_ne_zero.mpr h1)
  have ht1 : t ≠ 1 := by
    intro h
    have hh := (div_eq_iff (sub_ne_zero.mpr h1)).mp h
    have hnum : (1728:K) ≠ 0 := by norm_num
    apply hnum
    linear_combination hh
  change 4*(-3*t)^3+27*(-2*t)^2 ≠ 0
  rw [show 4*(-3*t)^3+27*(-2*t)^2=108*t^2*(1-t) by ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)) (sub_ne_zero.mpr ht1.symm)

theorem reference_j (j : K) (h0 : j ≠ 0) (h1 : j ≠ 1728) :
    jOf (refA j) (refB j) = j := by
  have hz := reference_nonzero j h0 h1
  unfold jOf
  apply (div_eq_iff hz).mpr
  unfold refA refB referenceT
  field_simp [sub_ne_zero.mpr h1]
  ring

theorem delta_numerator (a b x y : K) (h : y^2 = x^3+a*x+b) :
    x^4-2*a*x^2-8*b*x+a^2 = (3*x^2+a)^2-x*8*y^2 := by
  rw [h]
  ring


def legendreA (t : K) := -(t^2-t+1)/3
def legendreB (t : K) := -(t+1)*(2*t-1)*(t-2)/27

theorem legendre_shift (t x : K) :
    let X := x+(t+1)/3
    X*(X-1)*(X-t) = x^3+legendreA t*x+legendreB t := by
  dsimp [legendreA,legendreB]
  ring

theorem legendre_j (t : K) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    jOf (legendreA t) (legendreB t) =
       256*(t^2-t+1)^3/(t^2*(t-1)^2) := by
  have hd : t^2*(t-1)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h0)
    (pow_ne_zero _ (sub_ne_zero.mpr h1))
  have hs : 4*(legendreA t)^3+27*(legendreB t)^2 = -(t^2*(t-1)^2) := by
    unfold legendreA legendreB
    ring
  unfold jOf
  rw [hs]
  field_simp [hd,h0,sub_ne_zero.mpr h1]
  unfold legendreA
  ring

#print axioms reference_j
#print axioms delta_numerator
#print axioms legendre_j

end
end DynamicalLang
