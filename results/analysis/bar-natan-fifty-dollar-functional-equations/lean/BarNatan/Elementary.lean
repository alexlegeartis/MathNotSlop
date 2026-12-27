import BarNatan.Examples

/-! An elementary expression even on the two removable lines. No derivative,
limit or implicit root appears in the definitions of a₀ and b₀. -/
noncomputable section
open Real
namespace BarNatan

def B₁ (w : ℝ) := if w = 0 then 1/2 else (exp w - B w) / w

def C₀ (z : Plane) :=
  if z.2 = 0 then -B₁ z.1 / B z.1 else (A z.1 z.2 - 1) / z.2

def H₀ (z : Plane) :=
  if s z = 0 then (B₁ z.1 - B z.1) / 2 else (A z.1 z.2 - B (t z)) / s z

def a₀ (z : Plane) := H₀ z / B (L (t z))
def b₀ (z : Plane) := a₀ z - C₀ z / B (L (t z))

lemma B₁_eq (w : ℝ) : B₁ w = deriv B w := by
  unfold B₁
  split
  · subst w; exact deriv_B_zero.symm
  next h =>
    exact (div_eq_iff h).mpr (by linarith [B_deriv_identity w])

lemma C₀_eq (z : Plane) : C₀ z = C z := by
  unfold C₀
  split
  next h =>
    obtain ⟨x,y⟩ := z
    change y = 0 at h
    subst y
    rw [C_axis, B₁_eq]
  next h => exact (div_eq_iff h).mpr (by rw [mul_comm, mul_C])

lemma R_zero (z : Plane) : R 0 z = A z.1 z.2 - B (t z) := by
  simp [R, U, L, exp_log (B_pos _)]

lemma R_axis (x : ℝ) : divS (R 0) (x,-x) = (deriv B x - B x) / 2 := by
  have he : (fun r : ℝ => R 0 (x,r-x)) =
      (fun r => B x / B r) - (B ∘ fun r => x - r / 2) := by
    funext r
    rw [R_zero]
    simp only [A, t, Pi.sub_apply, Function.comp_apply]
    rw [show x + (r-x) = r by ring, show (x-(r-x))/2 = x-r/2 by ring]
  have h₁ := (hasDerivAt_const (0:ℝ) (B x)).div
    (analytic_B 0).differentiableAt.hasDerivAt (B_pos _).ne'
  have h₂ := ((analytic_B (x - 0/2)).differentiableAt.hasDerivAt).comp (0:ℝ)
    (((hasDerivAt_id' (0:ℝ)).div_const 2).const_sub x)
  change dslope (fun r : ℝ => R 0 (x,r-x)) 0 (x + -x) = _
  rw [add_neg_cancel, dslope_same, he]
  change deriv (((fun _ : ℝ => B x) / B) - (B ∘ fun r => x - r / 2)) 0 = _
  rw [(h₁.sub h₂).deriv, B_zero, deriv_B_zero]
  simp
  ring

lemma H₀_eq (z : Plane) : H₀ z = divS (R 0) z := by
  unfold H₀
  split
  next h =>
    obtain ⟨x,y⟩ := z
    change x+y = 0 at h
    have : y = -x := by linarith
    subst y
    rw [R_axis, B₁_eq]
  next h =>
    apply (div_eq_iff h).mpr
    rw [mul_comm, s, mul_divS, R_boundary, sub_zero, R_zero]

lemma a₀_eq : a₀ = f12 0 := by
  funext z
  simp [a₀, f12, H₀_eq, U]

lemma b₀_eq : b₀ = f21 0 := by
  funext z
  simp [b₀, f21, a₀_eq, C₀_eq, U]

end BarNatan
