import Harmonic
import Level
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace NP
open Set Metric Real
theorem H_smooth : ContDiff ℝ (⊤ : ℕ∞) H := by
  have hp (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x : V => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold H
  fun_prop
def u (t : ℝ) (x : V) : ℝ := 1 + t * H x
def energy (t : ℝ) (x : V) : ℝ := qnorm x * (u t x)^2
def domain (t : ℝ) : Set V := levelSet 2 (energy t)
theorem u_smooth (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (u t) := by
  unfold u
  exact contDiff_const.add (contDiff_const.mul H_smooth)
theorem energy_smooth (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (energy t) :=
  qnorm_smooth.mul ((u_smooth t).pow 2)

theorem lap_u (t : ℝ) (x : V) : Lap (u t) x = 0 := by
  unfold Lap u
  simp_rw [deriv_const_add, deriv_const_mul_field]
  rw [← Finset.mul_sum]
  change t * Lap H x = 0
  rw [lap_H,mul_zero]

theorem grad_u (t : ℝ) (x : V) : grad (u t) x = t • grad H x := by
  apply ext3 <;> change fderiv ℝ (u t) x _ = t * fderiv ℝ H x _
  all_goals
    unfold u
    rw [fderiv_const_add]
    change fderiv ℝ (fun y => t • H y) x _ = _
    have he : (fun y => t • H y) = t • H := rfl
    rw [he, fderiv_const_smul (H_smooth.differentiable (by simp) x)]
    rfl

theorem H_reflect (x : V) : H (reflect x) = -H x := by
  simp [H,reflect]
  ring
@[simp] theorem H_north : H north = 0 := by norm_num [H,north]
@[simp] theorem H_south : H south = 0 := by norm_num [H,south]
@[simp] theorem H_zero : H 0 = 0 := by simp [H]
@[simp] theorem energy_north (t : ℝ) : energy t north = 1 := by simp [energy,qnorm,u]
@[simp] theorem energy_south (t : ℝ) : energy t south = 1 := by simp [energy,qnorm,u]
@[simp] theorem energy_zero (t : ℝ) : energy t 0 = 0 := by simp [energy,qnorm]

theorem H_bound {x : V} (hx : ‖x‖ ≤ 2) : |H x| ≤ 34 := by
  have b0 := coords_le x 2 (by norm_num) hx 0
  have b1 := coords_le x 2 (by norm_num) hx 1
  have b2 := coords_le x 2 (by norm_num) hx 2
  have h0 : |x 0|^2 ≤ 4 := by nlinarith [abs_nonneg (x 0)]
  have h1 : |x 1|^2 ≤ 4 := by nlinarith [abs_nonneg (x 1)]
  have h2 : |x 2|^3 ≤ 8 := by
    calc
      _ = |x 2|^2 * |x 2| := by ring
      _ ≤ 4 * 2 := by gcongr; nlinarith [abs_nonneg (x 2)]
      _ = _ := by norm_num
  have h3 : 3 * |x 2| * (|x 0|^2 + |x 1|^2)/2 ≤ 24 := by
    calc
      _ ≤ (3:ℝ) * 2 * (4+4)/2 := by gcongr
      _ = _ := by norm_num
  calc
    |H x| = |x 2 ^ 3 - 3*x 2*(x 0^2+x 1^2)/2 - x 2| := rfl
    _ ≤ |x 2 ^ 3 - 3*x 2*(x 0^2+x 1^2)/2| + |x 2| := abs_sub _ _
    _ ≤ |x 2^3| + |3 * x 2 * (x 0^2 + x 1^2) / 2| + |x 2| :=
      by gcongr; exact abs_sub _ _
    _ = |x 2|^3 + 3 * |x 2| *(|x 0|^2 + |x 1|^2)/2 + |x 2| := by
      rw [abs_pow,abs_div,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ)≤3 by norm_num),
          abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_of_nonneg (by positivity : 0 ≤ x 0^2+x 1^2)]
      simp [sq_abs]
    _ ≤ 34 := by linarith

theorem u_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1/100) {x : V} (hx : ‖x‖ ≤ 2) :
    1/2 < u t x := by
  have hb := (abs_le.mp (H_bound hx)).1
  unfold u
  have hm := mul_le_mul_of_nonneg_left hb ht.le
  nlinarith

theorem energy_outer {t : ℝ} (ht : 0 < t) (ht' : t < 1/100) (x : V)
    (hx : x ∈ sphere (0 : V) 2) : 1 < energy t x := by
  have he : ‖x‖ = 2 := by simpa [dist_zero_right] using hx
  have hu := u_pos ht ht' (le_of_eq he)
  unfold energy qnorm
  rw [he]
  nlinarith [sq_nonneg (u t x - 1/2)]

theorem stable_energy (hs : Stability) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → StrongConvexOn (closedBall (0 : V) 2) 1 (energy t) := by
  let g : V → ℝ := fun x => 2 * qnorm x * H x
  let h : V → ℝ := fun x => qnorm x * H x^2
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (contDiff_const.mul qnorm_smooth).mul H_smooth
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := qnorm_smooth.mul (H_smooth.pow 2)
  obtain ⟨ε,hε,he⟩ := hs 2 2 qnorm g h (by norm_num) (by norm_num)
    qnorm_smooth hg hh (qnorm_strong 2)
  refine ⟨ε,hε, fun t ht => ?_⟩
  have eq : energy t = fun x => qnorm x + t*g x + t^2*h x := by
    funext x; unfold energy u g h; ring
  rw [eq]
  simpa using he t ht
end NP
