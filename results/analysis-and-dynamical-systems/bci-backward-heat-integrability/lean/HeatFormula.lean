import Series
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- Classical translated Fourier integral of the Gaussian (real part).
See pinned Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform,
integral_cexp_quadratic and fourierIntegral_gaussian; stated explicitly
because this optional import closure is not cached. -/
def GaussianCosIntegral : Prop :=
  ∀ (a m ω c : ℝ), 0 < a →
    (∫ y : ℝ, Real.exp (-a*(y-m)^2)*Real.cos (ω*(y-c))) =
    Real.sqrt (Real.pi/a) * Real.exp (-ω^2/(4*a)) * Real.cos (ω*(m-c))
theorem heat_packet (gauss : GaussianCosIntegral) {a r ω c t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    heat t (packet a r ω c) x = evolved a r ω c t x := by
  let Q := q r t
  let B := Q/(4*t)
  let m := c+(x-c)/Q
  have hQ : 0 < Q := q_pos ht.le
  have hB : 0 < B := by positivity
  have hs : Real.sqrt (4*Real.pi*t) ≠ 0 := by positivity
  have hcomp (y : ℝ) : -(x-y)^2/(4*t) + -(y-c)^2/r^2 =
      -(x-c)^2/(r^2*Q) + (-B*(y-m)^2) := by
    dsimp [Q,B,m,q]
    field_simp
    ring
  have heq : (fun y : ℝ => (Real.sqrt (4*Real.pi*t))⁻¹ *
        Real.exp (-(x-y)^2/(4*t)) * packet a r ω c y) =
      fun y => ((Real.sqrt (4*Real.pi*t))⁻¹ * a * Real.exp (-(x-c)^2/(r^2*Q))) *
         (Real.exp (-B*(y-m)^2) * Real.cos (ω*(y-c))) := by
    funext y
    unfold packet
    calc
      _ = (Real.sqrt (4*Real.pi*t))⁻¹ * a *
          Real.exp (-(x-y)^2/(4*t) + -(y-c)^2/r^2) * Real.cos (ω*(y-c)) := by
            rw [Real.exp_add]; ring
      _ = _ := by rw [hcomp, Real.exp_add]; ring
  unfold heat
  rw [heq, integral_const_mul, gauss B m ω c hB]
  have hfreq : -ω^2/(4*B) = -t*ω^2/Q := by dsimp [B]; field_simp
  have hphase : ω*(m-c)=ω*(x-c)/Q := by dsimp [m]; ring
  have hsqrt : (Real.sqrt (4*Real.pi*t))⁻¹ * Real.sqrt (Real.pi/B) =
      (Real.sqrt Q)⁻¹ := by
    have hpos : 0 < 4*Real.pi*t := by positivity
    have hroot : Real.sqrt Q * Real.sqrt (Real.pi/B) = Real.sqrt (4*Real.pi*t) := by
      rw [← Real.sqrt_mul hQ.le]
      congr 1
      dsimp [B]
      field_simp
    have hQsqrt : Real.sqrt Q ≠ 0 := by positivity
    field_simp
    linarith only [hroot]
  rw [hfreq,hphase]
  unfold evolved
  change _ = a/Real.sqrt Q * Real.exp (-t*ω^2/Q-(x-c)^2/(r^2*Q)) * Real.cos (ω*(x-c)/Q)
  rw [show -t*ω^2/Q-(x-c)^2/(r^2*Q) = -t*ω^2/Q+(-(x-c)^2/(r^2*Q)) by ring, Real.exp_add]
  calc
    _ = ((Real.sqrt (4*Real.pi*t))⁻¹*Real.sqrt (Real.pi/B))*a *
      Real.exp (-t*ω^2/Q)*Real.exp (-(x-c)^2/(r^2*Q))*Real.cos (ω*(x-c)/Q) := by ring
    _ = _ := by rw [hsqrt]; ring
end
end BCI
