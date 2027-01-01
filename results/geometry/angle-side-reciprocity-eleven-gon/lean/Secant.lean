import Phase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

namespace ASR
open Set

theorem scalar_secant_order (f g : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hl : ∀ x y, |g x-g y|≤|x-y|) {a b c r : ℝ}
    (hab : b<a) (ha : |a-c|≤r) (hb : |b-c|≤r) :
    |f a-f b-g c*(a-b)|≤r*|a-b| := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (continuousOn_of_forall_continuousAt fun x _ ↦ (hd x).continuousAt)
    (fun x _ ↦ hd x)
  have hc : |u-c|≤r := by
    have h1 := abs_le.mp ha
    have h2 := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  have h := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  rw [show f a-f b-g c*(a-b)=(g u-g c)*(a-b) by linear_combination -h,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hl u c).trans hc) (abs_nonneg _)

theorem scalar_secant (f g : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hl : ∀ x y, |g x-g y|≤|x-y|) {a b c r : ℝ}
    (ha : |a-c|≤r) (hb : |b-c|≤r) :
    |f a-f b-g c*(a-b)|≤r*|a-b| := by
  rcases lt_trichotomy b a with h|h|h
  · exact scalar_secant_order f g hd hl h ha hb
  · subst b; simp
  · have H := scalar_secant_order f g hd hl h hb ha
    rw [← abs_neg (f a-f b-g c*(a-b)),← abs_neg (a-b)]
    convert H using 2 <;> ring

noncomputable def rad (a b : ℝ) : ℝ := (|a|+|b|)/2

theorem rad_nonneg (a b : ℝ) : 0≤rad a b := by unfold rad; positivity

theorem phase_sub (a b : ℝ) (w v : Plane) :
    phase a b w-phase a b v=phase a b (w-v) := by
  simp [phase]; ring
theorem phase_bound (a b : ℝ) (w v : Plane) :
    |phase a b w-phase a b v|≤rad a b*‖w-v‖ := by
  rw [phase_sub,phase,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ (|a*(w-v).1|+|b*(w-v).2|)/2 := by gcongr; exact abs_add_le _ _
    _ ≤ (|a| *‖w-v‖+|b| *‖w-v‖)/2 := by
      rw [abs_mul,abs_mul]
      gcongr
      · exact norm_fst _
      · exact norm_snd _
    _ = _ := by unfold rad; ring

theorem secant_phase (f g : ℝ→ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (hl : ∀ x y, |g x-g y|≤|x-y|) (a b : ℝ) (w v : Plane)
    (hw : ‖w-center‖≤rho) (hv : ‖v-center‖≤rho) :
    |f (phase a b w)-f (phase a b v)-g (phase a b center)*phase a b (w-v)|
      ≤ rad a b^2*rho*‖w-v‖ := by
  have ha := (phase_bound a b w center).trans
    (mul_le_mul_of_nonneg_left hw (rad_nonneg a b))
  have hb := (phase_bound a b v center).trans
    (mul_le_mul_of_nonneg_left hv (rad_nonneg a b))
  have H := scalar_secant f g hd hl ha hb
  rw [←phase_sub a b w v]
  calc
    _ ≤ (rad a b*rho)*|phase a b w-phase a b v| := H
    _ ≤ (rad a b*rho)*(rad a b*‖w-v‖) :=
      mul_le_mul_of_nonneg_left (phase_bound a b w v) (mul_nonneg (rad_nonneg ..) (by unfold rho; positivity))
    _ = _ := by ring

theorem sin_phase (a b : ℝ) (w v : Plane)
    (hw : ‖w-center‖≤rho) (hv : ‖v-center‖≤rho) :
    |Real.sin (phase a b w)-Real.sin (phase a b v)-
      Real.cos (phase a b center)*phase a b (w-v)|≤rad a b^2*rho*‖w-v‖ :=
  secant_phase Real.sin Real.cos Real.hasDerivAt_sin Real.abs_cos_sub_cos_le a b w v hw hv

theorem cos_phase (a b : ℝ) (w v : Plane)
    (hw : ‖w-center‖≤rho) (hv : ‖v-center‖≤rho) :
    |Real.cos (phase a b w)-Real.cos (phase a b v)+
      Real.sin (phase a b center)*phase a b (w-v)|≤rad a b^2*rho*‖w-v‖ := by
  convert secant_phase Real.cos (fun t ↦ -Real.sin t) Real.hasDerivAt_cos
    (fun x y ↦ by rw [show -Real.sin x - -Real.sin y=-(Real.sin x-Real.sin y) by ring,abs_neg]
                  exact Real.abs_sin_sub_sin_le x y) a b w v hw hv using 1 <;> ring

end ASR
