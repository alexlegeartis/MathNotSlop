import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped ComplexConjugate
namespace BK
noncomputable section

abbrev inDisk (z : ℂ) : Prop := ‖z‖ < 1

def pseudo (z w : ℂ) : ℝ := ‖z-w‖ / ‖1-conj w*z‖
def rise (x y : ℝ) : ℝ := (x+y)/(1+x*y)

lemma gap (z w : ℂ) : ‖1 - conj w * z‖ ^ 2 =
    ‖z - w‖ ^ 2 + (1 - ‖z‖^2)*(1 - ‖w‖^2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma gap_pos {z w : ℂ} (hz : inDisk z) (hw : inDisk w) :
    0 < (1-‖z‖^2)*(1-‖w‖^2) :=
  mul_pos (by dsimp [inDisk] at hz; nlinarith [norm_nonneg z])
    (by dsimp [inDisk] at hw; nlinarith [norm_nonneg w])

lemma denom_pos {z w : ℂ} (hz : inDisk z) (hw : inDisk w) :
    0 < ‖1-conj w*z‖ := by
  by_contra! h
  have H := le_antisymm h (norm_nonneg _)
  have g := gap z w
  rw [H] at g
  nlinarith [sq_nonneg ‖z-w‖,gap_pos hz hw]

lemma pseudo_nonneg (z w : ℂ) : 0 ≤ pseudo z w := by
  unfold pseudo; positivity

lemma pseudo_lt_one {z w : ℂ} (hz : inDisk z) (hw : inDisk w) : pseudo z w < 1 := by
  have hd := denom_pos hz hw
  rw [pseudo,div_lt_one hd]
  nlinarith [gap z w,gap_pos hz hw,norm_nonneg (z-w)]

lemma pseudo_symm (z w : ℂ) : pseudo z w = pseudo w z := by
  unfold pseudo
  rw [norm_sub_rev z w]
  congr 1
  have h := Complex.norm_conj (1-conj w*z)
  simpa only [map_sub,map_one,map_mul,Complex.conj_conj,mul_comm] using h.symm

@[simp] lemma pseudo_zero (z : ℂ) : pseudo z 0 = ‖z‖ := by simp [pseudo]
@[simp] lemma pseudo_self (z : ℂ) : pseudo z z = 0 := by simp [pseudo]

lemma rise_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ rise x y := by unfold rise; positivity
lemma rise_lt_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x < 1) (hy' : y < 1) : rise x y < 1 := by
  unfold rise
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy')]
lemma rise_comm (x y : ℝ) : rise x y = rise y x := by unfold rise; rw [add_comm x y,mul_comm x y]
lemma rise_mono_left {x y s : ℝ} (h : x ≤ y) (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    rise x s ≤ rise y s := by
  have hy := hx.trans h
  unfold rise
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-s^2 by nlinarith)]
lemma rise_mono_right {x s t : ℝ} (h : s ≤ t) (hs : 0 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    rise x s ≤ rise x t := by
  rw [rise_comm x s,rise_comm x t]
  exact rise_mono_left h hs hx hx'
lemma self_le_rise {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) : x ≤ rise x y := by
  rw [rise,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hy (show 0 ≤ 1-x^2 by nlinarith)]

/-- Pseudohyperbolic separation is maximized at opposite arguments. -/
lemma pseudo_le {z w : ℂ} (hz : inDisk z) (hw : inDisk w) :
    pseudo z w ≤ rise ‖z‖ ‖w‖ := by
  have p := gap_pos hz hw
  have hd := denom_pos hz hw
  unfold pseudo rise
  apply (div_le_div_iff₀ hd (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  have he : (1+‖z‖*‖w‖)^2 =
      (‖z‖+‖w‖)^2 + (1-‖z‖^2)*(1-‖w‖^2) := by ring
  rw [mul_pow,mul_pow,he,gap]
  have h := pow_le_pow_left₀ (norm_nonneg (z-w)) (norm_sub_le z w) 2
  linarith only [mul_le_mul_of_nonneg_right h p.le]

/-- Reverse radial separation, obtained from the same squared-norm gap. -/
lemma radial_lower {z w : ℂ} (hz : inDisk z) (hw : inDisk w) (h : ‖w‖ ≤ ‖z‖) :
    (‖z‖-‖w‖)/(1-‖z‖*‖w‖) ≤ pseudo z w := by
  have hproduct : ‖z‖*‖w‖ < 1 := by
    dsimp [inDisk] at hz hw
    calc ‖z‖*‖w‖ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
         _ < 1 := by simpa using hz
  have p := gap_pos hz hw
  have hd := denom_pos hz hw
  unfold pseudo
  apply (div_le_div_iff₀ (sub_pos.mpr hproduct) hd).mpr
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  have he : (1-‖z‖*‖w‖)^2 = (‖z‖-‖w‖)^2 + (1-‖z‖^2)*(1-‖w‖^2) := by ring
  rw [mul_pow,mul_pow,gap,he]
  have htri : ‖z‖ - ‖w‖ ≤ ‖z-w‖ := norm_sub_norm_le z w
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr h) htri 2
  linarith only [mul_le_mul_of_nonneg_right hsq p.le]

lemma radial_bound {z w : ℂ} (hz : inDisk z) (hw : inDisk w) :
    ‖z‖ ≤ rise ‖w‖ (pseudo z w) := by
  have hn := pseudo_nonneg z w
  by_cases h : ‖z‖ ≤ ‖w‖
  · exact h.trans (self_le_rise (norm_nonneg _) hn hw.le)
  have hp : ‖z‖*‖w‖ < 1 := by
    calc ‖z‖*‖w‖ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
         _ < 1 := by simpa using hz
  have hr := (div_le_iff₀ (sub_pos.mpr hp)).mp (radial_lower hz hw (le_of_not_ge h))
  rw [rise,le_div_iff₀ (by positivity)]
  linarith only [hr]

#print axioms pseudo_le
#print axioms radial_bound
end
end BK
