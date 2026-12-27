import BarNatan.Division
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The literal fractions on p. 2 of FiftyDollarsBounty.pdf and their cancellation. -/
noncomputable section
open Real Filter
open scoped Topology
namespace BarNatan

def s (z : Plane) : ℝ := z.1 + z.2
def t (z : Plane) : ℝ := (z.1 - z.2) / 2
def weight (a b : Fn) (z : Plane) : ℝ := z.1 * a z + z.2 * b z

@[simp] lemma s_swap (z : Plane) : s z.swap = s z := add_comm _ _
@[simp] lemma t_swap (z : Plane) : t z.swap = -t z := by simp [t]; ring

/-- Equation (1), with u = x a + y b. -/
def first (x y a b u : ℝ) : Prop :=
  exp (-(x+y)-u) * ((-y + exp u * (x+y)) * a + y*b) / ((x+y)*u) =
    exp (-(x+y)) * (exp x - 1) / (x * (exp (x+y) - 1))

/-- Equation (2), with a', b' evaluated at (y,x) and v = y a' + x b'.
The exponential on the right multiplies only x b'. -/
def second (x y a b a' b' u v : ℝ) : Prop :=
  exp (-x-u) * (x*y*(a-b) + exp u*y*(x+y)*b + exp ((x+y)/2)*x*u) / ((x+y)*u) =
    (exp (-v)*x*b' + y*a') / v

/-- The two domains are independent. No value of a fraction at a zero denominator is used. -/
def Printed (a b : Fn) : Prop :=
  ∀ z : Plane, let x := z.1; let y := z.2
    let u := weight a b z
    let v := weight a b z.swap
    ((x+y)*u ≠ 0 → x * (exp (x+y) - 1) ≠ 0 → first x y (a z) (b z) u) ∧
    ((x+y)*u ≠ 0 → v ≠ 0 → second x y (a z) (b z) (a z.swap) (b z.swap) u v)

/-- On this open set both equations and their transposes have nonzero denominators. -/
def Regular (a b : Fn) (z : Plane) : Prop :=
  z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ s z ≠ 0 ∧ weight a b z ≠ 0 ∧ weight a b z.swap ≠ 0

/-- Requiring a genuine domain excludes the vacuous case xa + yb identically zero. -/
structure Solution (a b : Fn) : Prop where
  left : Analytic a
  right : Analytic b
  nonempty : ∃ z, Regular a b z
  equations : Printed a b

/-- The removable quotient (exp w - 1)/w. -/
def B (w : ℝ) := if w = 0 then 1 else (exp w - 1) / w

lemma B_dslope : B = dslope exp 0 := by
  funext w
  by_cases hw : w = 0
  · simp [hw, B, dslope_same, Real.deriv_exp]
  · simp [B, hw, dslope_of_ne _ hw, slope_def_field]

@[simp] lemma B_zero : B 0 = 1 := by simp [B]

lemma mul_B (w : ℝ) : w * B w = exp w - 1 := by
  simpa [B_dslope, smul_eq_mul] using sub_smul_dslope exp 0 w

lemma mul_B_neg (w : ℝ) : w * B (-w) = 1 - exp (-w) := by
  linear_combination -mul_B (-w)

lemma B_div {w : ℝ} (hw : w ≠ 0) : B w = (exp w - 1) / w :=
  (eq_div_iff hw).mpr (by rw [mul_comm, mul_B])

lemma B_pos (w : ℝ) : 0 < B w := by
  rcases lt_trichotomy w 0 with h|h|h
  · rw [B_div h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
  · simp [h]
  · rw [B_div h.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h

lemma B_neg (w : ℝ) : B (-w) = exp (-w) * B w := by
  by_cases h : w = 0
  · simp [h]
  apply mul_left_cancel₀ h
  rw [mul_B_neg, mul_left_comm, mul_B, mul_sub, ← exp_add]
  simp

@[fun_prop] lemma analytic_B (w : ℝ) : AnalyticAt ℝ B w := by
  by_cases h : w = 0
  · subst w
    obtain ⟨p,hp⟩ := (analyticAt_rexp : AnalyticAt ℝ exp 0)
    rw [B_dslope]
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  apply ((analyticAt_rexp.fun_sub (analyticAt_const (v := (1 : ℝ)))).fun_div
    analyticAt_id h).congr
  filter_upwards [continuousAt_id.eventually_ne h] with z hz
  exact (B_div hz).symm

def A (x y : ℝ) := B x / B (x + y)

/-- The same expression is used for both left sides and the transposed right side. -/
def N (s a u : ℝ) := exp (-u) + s * a * B (-u)

lemma balance (x y : ℝ) : exp (-x) * ((x+y) - x * A x y) = y * A y x := by
  unfold A
  rw [add_comm y x]
  have h := (B_pos (x+y)).ne'
  field_simp
  rw [mul_B, mul_B, mul_B, exp_add, exp_neg]
  field_simp
  ring

lemma first_iff {x y a b u : ℝ} (hw : u = x*a + y*b) (hu : u ≠ 0)
    (hs : x+y ≠ 0) (hx : x ≠ 0) :
    first x y a b u ↔ N (x+y) a u = A x y := by
  have he : exp (-(x+y)-u) * ((-y + exp u * (x+y)) * a + y*b) =
      exp (-(x+y)) * (u * N (x+y) a u) := by
    unfold N
    rw [exp_sub, div_eq_mul_inv, ← exp_neg]
    have hc : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [mul_assoc (exp (-(x+y)))]
    congr 1
    linear_combination -exp (-u) * hw + (x+y)*a * hc - (x+y)*a * mul_B_neg u
  unfold first A
  rw [he, ← mul_B x, ← mul_B (x+y)]
  have h := (B_pos (x+y)).ne'
  have he' := exp_ne_zero (-(x+y))
  field_simp

lemma left_cancellation {x y a b u : ℝ} (hw : u = x*a + y*b) (hu : u ≠ 0)
    (hs : x+y ≠ 0) :
    (x+y) * (exp (-x-u) * (x*y*(a-b) + exp u*y*(x+y)*b + exp ((x+y)/2)*x*u) /
      ((x+y)*u)) =
      exp (-x) * ((x+y) - x * N (x+y) a u) + x * exp (-((x-y)/2)-u) := by
  have h₁ : exp (-x-u) = exp (-x) * exp (-u) := by rw [sub_eq_add_neg, exp_add]
  have h₂ : exp (-x-u) * exp u = exp (-x) := by rw [← exp_add]; congr 1; ring
  have h₃ : exp (-x-u) * exp ((x+y)/2) = exp (-((x-y)/2)-u) := by
    rw [← exp_add]; congr 1; ring
  rw [← mul_div_assoc, mul_div_mul_left _ _ hs, div_eq_iff hu]
  unfold N
  linear_combination x*y*(a-b)*h₁ + y*(x+y)*b*h₂ + x*u*h₃ +
    exp (-x)*(x * exp (-u) - (x+y))*hw + exp (-x)*x*(x+y)*a*mul_B_neg u

lemma right_cancellation {x y a' b' v : ℝ} (hw : v = y*a' + x*b') (hv : v ≠ 0) :
    (x+y) * ((exp (-v)*x*b' + y*a') / v) =
      y * N (y+x) a' v + x * exp (-v) := by
  rw [← mul_div_assoc, div_eq_iff hv]
  unfold N
  linear_combination -(x+y) * exp (-v)*hw - (x+y)*y*a'*mul_B_neg v

/-- With both first equations in regular form, the sole residual is a difference
of exponentials. The factor x is retained so that x = 0 is covered too. -/
lemma second_iff {x y a b a' b' u v : ℝ} (hw : u = x*a + y*b)
    (hw' : v = y*a' + x*b') (hu : u ≠ 0) (hv : v ≠ 0) (hs : x+y ≠ 0)
    (h : N (x+y) a u = A x y) (h' : N (y+x) a' v = A y x) :
    second x y a b a' b' u v ↔ x = 0 ∨ v = u + (x-y)/2 := by
  unfold second
  rw [← mul_right_inj' hs, left_cancellation hw hu hs, right_cancellation hw' hv,
    h, h', balance, add_right_inj, mul_eq_mul_left_iff, Real.exp_injective.eq_iff]
  constructor
  · rintro (h₀|h₀)
    · right; linarith
    · exact Or.inl h₀
  · rintro (h₀|h₀)
    · exact Or.inr h₀
    · left; linarith

/-- A pair of identities of analytic functions with no singular denominators. -/
def Reduced (a b : Fn) : Prop :=
  ∀ z, N (s z) (a z) (weight a b z) = A z.1 z.2 ∧
       weight a b z.swap = weight a b z + t z

theorem Reduced.printed {a b : Fn} (h : Reduced a b) : Printed a b := by
  intro z
  constructor
  · intro hsu hx
    exact (first_iff rfl (right_ne_zero_of_mul hsu) (left_ne_zero_of_mul hsu)
      (left_ne_zero_of_mul hx)).mpr (h z).1
  · intro hsu hv
    exact (second_iff rfl rfl (right_ne_zero_of_mul hsu) hv (left_ne_zero_of_mul hsu)
      (h z).1 (h z.swap).1).mpr (.inr (h z).2)

end BarNatan
