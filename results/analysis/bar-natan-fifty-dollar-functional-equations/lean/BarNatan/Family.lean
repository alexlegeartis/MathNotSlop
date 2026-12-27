import BarNatan.Regular

/-! An analytic family and its inverse. -/
noncomputable section
open Real
namespace BarNatan

def Symmetric (k : Fn) := ∀ z, k z.swap = k z

def L (w : ℝ) := log (B w)
@[simp] lemma L_zero : L 0 = 0 := by simp [L]
lemma analytic_L (w : ℝ) : AnalyticAt ℝ L w := (analytic_B w).log (B_pos w)
lemma L_neg (w : ℝ) : L (-w) = L w - w := by
  unfold L
  rw [B_neg, log_mul (exp_ne_zero _) (B_pos w).ne', log_exp]
  ring

/-- Free scalar parameterization. -/
def U (k : Fn) (z : Plane) := -L (t z) + s z * k z
def C : Fn := divY (fun z => A z.1 z.2)
def R (k : Fn) (z : Plane) := A z.1 z.2 - exp (-U k z)

/-- Division on the line s = 0 is filled in by the derivative in the s-coordinate. -/
def f12 (k : Fn) (z : Plane) := divS (R k) z / B (-U k z)
def f21 (k : Fn) (z : Plane) := f12 k z - C z / B (-U k z)

def parameter (a b : Fn) := divS (fun z => weight a b z + L (t z))

lemma analytic_U {k : Fn} (hk : Analytic k) : Analytic (U k) :=
  fun z => ((analytic_L _).comp (analytic_t z)).neg.fun_add ((analytic_s z).fun_mul (hk z))

lemma analytic_C : Analytic C := analytic_divY analytic_A

lemma analytic_R {k : Fn} (hk : Analytic k) : Analytic (R k) :=
  fun z => (analytic_A z).fun_sub (analytic_U hk z).neg.rexp

lemma analytic_f12 {k : Fn} (hk : Analytic k) : Analytic (f12 k) :=
  fun z => (analytic_divS (analytic_R hk) z).fun_div
    ((analytic_B _).comp (analytic_U hk z).neg) (B_pos _).ne'

lemma analytic_f21 {k : Fn} (hk : Analytic k) : Analytic (f21 k) :=
  fun z => (analytic_f12 hk z).fun_sub ((analytic_C z).fun_div
    ((analytic_B _).comp (analytic_U hk z).neg) (B_pos _).ne')

lemma analytic_parameter {a b : Fn} (ha : Analytic a) (hb : Analytic b) :
    Analytic (parameter a b) :=
  analytic_divS fun z => (analytic_weight ha hb z).fun_add ((analytic_L _).comp (analytic_t z))

lemma U_flip {k : Fn} (hsym : Symmetric k) (z : Plane) : U k z.swap = U k z + t z := by
  unfold U
  rw [hsym, t_swap, s_swap, L_neg]
  ring

lemma R_boundary (k : Fn) (x : ℝ) : R k (x, -x) = 0 := by
  have ht : t (x,-x) = x := by unfold t; dsimp; ring
  simp [R, U, ht, A, s, L, exp_log (B_pos x)]

lemma mul_C (z : Plane) : z.2 * C z = A z.1 z.2 - 1 := by
  rw [C, mul_divY]
  simp [A, (B_pos z.1).ne']

lemma f12_identity (k : Fn) (z : Plane) :
    s z * f12 k z * B (-U k z) = A z.1 z.2 - exp (-U k z) := by
  rw [f12, mul_assoc, div_mul_cancel₀ _ (B_pos _).ne', s, mul_divS, R_boundary, sub_zero]
  rfl

lemma weight_family (k : Fn) (z : Plane) : weight (f12 k) (f21 k) z = U k z := by
  apply mul_right_cancel₀ (B_pos (-U k z)).ne'
  have hc : z.2 * (C z / B (-U k z)) * B (-U k z) = A z.1 z.2 - 1 := by
    rw [mul_assoc, div_mul_cancel₀ _ (B_pos _).ne', mul_C]
  have ha := f12_identity k z
  unfold s at ha
  unfold weight f21
  linear_combination ha - hc - mul_B_neg (U k z)

theorem family_solution {k : Fn} (hk : Analytic k) (hsym : Symmetric k) :
    Solution (f12 k) (f21 k) := by
  refine Reduced.solution ?_ (analytic_f12 hk) (analytic_f21 hk)
  intro z
  rw [weight_family, weight_family, U_flip hsym]
  exact ⟨by unfold N; rw [f12_identity]; ring, rfl⟩

/-- Direct formulas away from the removable loci. -/
theorem elementary_form (k : Fn) (z : Plane) (hs : s z ≠ 0) (hy : z.2 ≠ 0) :
    f12 k z = (A z.1 z.2 - exp (-U k z)) / (s z * B (-U k z)) ∧
    f21 k z = f12 k z - (A z.1 z.2 - 1) / (z.2 * B (-U k z)) := by
  constructor
  · apply (eq_div_iff (mul_ne_zero hs (B_pos _).ne')).mpr
    rw [← f12_identity]; ring
  · rw [f21, ← mul_C, mul_div_mul_left _ _ hy]

lemma weight_parameter {a b : Fn} (h : Reduced a b) (z : Plane) :
    U (parameter a b) z = weight a b z := by
  have ht : t (z.1, -z.1) = z.1 := by unfold t; dsimp; ring
  have hl : L z.1 = -weight a b (z.1, -z.1) := by
    rw [L, ← h.boundary, log_exp]
  rw [U, parameter, s, mul_divS, ht, hl]
  ring

lemma symmetric_of_U {k : Fn} (hk : Analytic k) (h : ∀ z, U k z.swap = U k z + t z) :
    Symmetric k := by
  suffices (fun z => k z.swap) = k from congrFun this
  refine dense_ext dense_s hk.flip.cont hk.cont ?_
  intro z hz
  apply mul_left_cancel₀ (show s z ≠ 0 from hz)
  have he := h z
  rw [U, U, s_swap, t_swap, L_neg] at he
  linarith

lemma Solution.symmetric_parameter {a b : Fn} (h : Solution a b) :
    Symmetric (parameter a b) := by
  apply symmetric_of_U (analytic_parameter h.left h.right)
  intro z
  rw [weight_parameter h.reduced, weight_parameter h.reduced]
  exact (h.reduced z).2

theorem parameter_family {k : Fn} (hk : Analytic k) :
    parameter (f12 k) (f21 k) = k := by
  refine dense_ext dense_s (analytic_parameter (analytic_f12 hk) (analytic_f21 hk)).cont hk.cont ?_
  intro z hz
  apply mul_left_cancel₀ (show s z ≠ 0 from hz)
  rw [parameter, s, mul_divS, weight_family, weight_family]
  simp [U, s]

/-- Two solutions with the same scalar u coincide. -/
lemma Solution.ext_weight {a b c d : Fn} (h : Solution a b) (g : Solution c d)
    (he : ∀ z, weight a b z = weight c d z) : a = c ∧ b = d := by
  have ha : a = c := by
    refine dense_ext dense_s h.left.cont g.left.cont ?_
    intro z hz
    have hn := (h.reduced z).1.trans (g.reduced z).1.symm
    rw [he, N, N, add_right_inj] at hn
    exact mul_left_cancel₀ (show s z ≠ 0 from hz) (mul_right_cancel₀ (B_pos _).ne' hn)
  refine ⟨ha, dense_ext dense_y h.right.cont g.right.cont ?_⟩
  intro z hz
  have hw := he z
  rw [weight, weight, ha, add_right_inj] at hw
  exact mul_left_cancel₀ (show z.2 ≠ 0 from hz) hw

theorem family_parameter {a b : Fn} (h : Solution a b) :
    a = f12 (parameter a b) ∧ b = f21 (parameter a b) := by
  apply h.ext_weight (family_solution (analytic_parameter h.left h.right) h.symmetric_parameter)
  intro z
  rw [weight_family, weight_parameter h.reduced]

/-- Complete classification of global real-analytic solutions of the two printed equations. -/
theorem classification (a b : Fn) :
    Solution a b ↔ ∃! k : Fn, Analytic k ∧ Symmetric k ∧ a = f12 k ∧ b = f21 k := by
  constructor
  · intro h
    refine ⟨parameter a b, ⟨analytic_parameter h.left h.right, h.symmetric_parameter,
      family_parameter h⟩, ?_⟩
    rintro k ⟨hk, _, rfl, rfl⟩
    exact (parameter_family hk).symm
  · rintro ⟨k, ⟨hk, he, rfl, rfl⟩, _⟩
    exact family_solution hk he

end BarNatan
