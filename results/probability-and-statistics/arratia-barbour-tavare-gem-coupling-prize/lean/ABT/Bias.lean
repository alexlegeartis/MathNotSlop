import ABT.Constant

/-! A finite-horizon value function for the affine comparison chain. The terminal
charge x makes the value differ from x by a bounded amount on the whole half-line. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def Nonexp (f : ℝ → ℝ) : Prop := ∀ x y, |f x - f y| ≤ |x-y|

lemma Nonexp.cont {f : ℝ → ℝ} (h : Nonexp f) : Continuous f := by
  have hl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using h x y
  exact hl.continuous

lemma Nonexp.integrable {α : Type*} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {f : ℝ → ℝ} (h : Nonexp f) {g : α → ℝ} (hg : Integrable g) :
    Integrable (fun a ↦ f (g a)) := by
  refine (hg.abs.add (integrable_const |f 0|)).mono'
    (h.cont.comp_aestronglyMeasurable hg.aestronglyMeasurable) (ae_of_all _ fun a ↦ ?_)
  change ‖f (g a)‖ ≤ |g a| + |f 0|
  rw [Real.norm_eq_abs]
  have hh := h (g a) 0
  linarith [abs_sub_le (f (g a)) (f 0) 0, show |g a-0| = |g a| by simp,
    show |f (g a)-0| = |f (g a)| by simp, show |f 0-0| = |f 0| by simp]

def ideal (f : ℝ → ℝ) (x : ℝ) (p : Box) := |x - affine x p| + f (affine x p)
def bias : ℕ → ℝ → ℝ
  | 0 => id
  | t+1 => fun x ↦ ∫ p, ideal (bias t) x p

lemma int_ideal {f : ℝ → ℝ} (h : Nonexp f) (x : ℝ) : Integrable (ideal f x) :=
  ((integrable_const x).sub (int_affine x)).abs.add (h.integrable (int_affine x))

lemma affine_diff (x y : ℝ) (p : Box) : |affine x p - affine y p| = |x-y| * u p := by
  have hu : 0 ≤ u p := lo _
  rw [show affine x p - affine y p = (x-y)*u p by unfold affine; ring, abs_mul, abs_of_nonneg hu]

lemma ideal_diff {f : ℝ → ℝ} (h : Nonexp f) (x y : ℝ) (p : Box) :
    |ideal f x p - ideal f y p| ≤ |x-y| := by
  have hu : u p ≤ 1 := top _
  have a := abs_abs_sub_abs_le (x-affine x p) (y-affine y p)
  rw [show x-affine x p - (y-affine y p) = (x-y)*(1-u p) by unfold affine; ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)] at a
  have b := h (affine x p) (affine y p)
  rw [affine_diff] at b
  unfold ideal
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

lemma bias_lip (t : ℕ) : Nonexp (bias t) := by
  induction t with
  | zero => exact fun _ _ ↦ le_rfl
  | succ t ih =>
    intro x y
    rw [bias, ← integral_sub (int_ideal ih x) (int_ideal ih y)]
    simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure Box))
      (f := fun p ↦ ideal (bias t) x p - ideal (bias t) y p) (C := |x-y|)
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact ideal_diff ih x y p)

lemma affine_nn {x : ℝ} (hx : 0 ≤ x) (p : Box) : 0 ≤ affine x p :=
  add_nonneg (mul_nonneg hx (lo _)) (lo _)

lemma bias_bounds (t : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ≤ bias t x ∧ bias t x ≤ x + 2*t := by
  induction t generalizing x with
  | zero => simp [bias]
  | succ t ih =>
    rw [bias]
    have h (p : Box) : x ≤ ideal (bias t) x p ∧ ideal (bias t) x p ≤ x + 2*(t+1:ℕ) := by
      obtain ⟨l,r⟩ := ih (affine_nn hx p)
      have ha : affine x p ≤ x + 1 :=
        add_le_add (mul_le_of_le_one_right hx (top _)) (top _)
      unfold ideal
      constructor
      · linarith [le_abs_self (x-affine x p)]
      · push_cast
        rw [abs_eq_max_neg, ← max_add_add_right, max_le_iff]
        constructor <;> linarith
    constructor
    · simpa using integral_mono (integrable_const x) (int_ideal (bias_lip t) x)
        (fun p ↦ (h p).1)
    · simpa using integral_mono (int_ideal (bias_lip t) x)
        (integrable_const (x + 2*(t+1:ℕ))) (fun p ↦ (h p).2)

def inc (t : ℕ) (x : ℝ) := bias (t+1) x - bias t x
def rate (t : ℕ) : ℝ := 2*(1/2:ℝ)^t
lemma rate_pos (t : ℕ) : 0 < rate t := by unfold rate; positivity
lemma rate_succ (t : ℕ) : rate (t+1) = rate t / 2 := by rw [rate,rate,pow_succ]; ring

lemma inc_step (t : ℕ) (x : ℝ) : inc (t+1) x = ∫ p, inc t (affine x p) := by
  rw [inc,bias]
  change (∫ p, ideal (bias (t+1)) x p) - (∫ p, ideal (bias t) x p) = _
  rw [← integral_sub (int_ideal (bias_lip (t+1)) x) (int_ideal (bias_lip t) x)]
  simp [ideal, inc]

lemma inc_lip (t : ℕ) (x y : ℝ) : |inc t x - inc t y| ≤ rate t * |x-y| := by
  induction t generalizing x y with
  | zero =>
    unfold inc
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    have a := (bias_lip 1) x y
    have b := (bias_lip 0) x y
    norm_num [rate] at *
    linarith
  | succ t ih =>
    have i (x : ℝ) : Integrable (fun p ↦ inc t (affine x p)) :=
      ((bias_lip (t+1)).integrable (int_affine x)).sub ((bias_lip t).integrable (int_affine x))
    rw [inc_step,inc_step,← integral_sub (i x) (i y)]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ p, rate t * |x-y| * u p := by
        refine integral_mono ((i x).sub (i y)).abs (int_u.const_mul _) fun p ↦ ?_
        exact (ih _ _).trans_eq (by rw [affine_diff,mul_assoc])
      _ = _ := by rw [integral_const_mul,mean_u,rate_succ]; ring

end ABT
