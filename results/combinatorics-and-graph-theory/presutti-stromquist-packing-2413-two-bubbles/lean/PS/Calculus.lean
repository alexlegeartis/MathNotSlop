import PS.Formula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Use x = 2t and u(x) = F(t). This is the integrand of (55) after
multiplication by 32/3. We derive the identity from the finite count. -/
noncomputable section
namespace PS
open Set intervalIntegral

def G (x y : ℝ) := (8*x-4)*y + (4*x-12)*y^2 - 8/3*y^3
def energy (u : ℝ → ℝ) (x : ℝ) := G x (u x)
def phi (u : ℝ → ℝ) := 3/32 * (1 + 8*(∫ x in (0:ℝ)..1, u x)^2 +
  ∫ x in (0:ℝ)..1, energy u x)

section
variable {f g : ℝ → ℝ} {a b x : ℝ}

theorem polyAdd (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => f t + g t) (a+b) x := hf.add hg
theorem polySub (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => f t - g t) (a-b) x := hf.sub hg
theorem polyMul (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => f t * g t) (a*g x + f x*b) x := hf.mul hg

/-- Differentiate a real polynomial and verify its derivative by normalization. -/
macro "poly_deriv" : tactic => `(tactic|
  (apply HasDerivAt.congr_deriv
   · with_reducible repeat' first | apply hasDerivAt_const | apply hasDerivAt_id'
                                  | apply polyAdd | apply polySub | apply polyMul
                                  | apply HasDerivAt.div_const | apply HasDerivAt.fun_pow
   · norm_num <;> ring))
end

namespace Sig

theorem up_area (s : Sig) (y : ℝ) :
    (s.up (y-s.width)).area - s.area = ∫ t in s.width..y, s.b + (t-s.width) := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => (s.up (t-s.width)).area)]
  · simp [area, up]
  · intro t _
    simp only [area, up]
    poly_deriv
  · apply Continuous.intervalIntegrable; fun_prop

theorem flat_area (s : Sig) (y : ℝ) :
    (s.flat (y-s.width)).area - s.area = ∫ _ in s.width..y, s.b := by
  simp [area, flat]; ring

set_option maxHeartbeats 800000 in
theorem up_cost (s : Sig) (y : ℝ) :
    (s.up (y-s.width)).cost - s.cost =
      ∫ t in s.width..y, G t (s.b + (t-s.width)) := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => (s.up (t-s.width)).cost)]
  · simp [cost, area, up]
  · intro t _
    simp only [cost, area, up, G, width]
    poly_deriv
  · apply Continuous.intervalIntegrable; unfold G; fun_prop

set_option maxHeartbeats 800000 in
theorem flat_cost (s : Sig) (y : ℝ) :
    (s.flat (y-s.width)).cost - s.cost = ∫ t in s.width..y, G t s.b := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => (s.flat (t-s.width)).cost)]
  · simp [cost, area, flat]
  · intro t _
    simp only [cost, area, flat, G, width]
    poly_deriv
  · apply Continuous.intervalIntegrable; unfold G; fun_prop

end Sig
end PS
