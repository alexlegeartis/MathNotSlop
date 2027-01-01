import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Greenspan
noncomputable section
abbrev Pt := ℂ × ℝ
abbrev U := {z : ℂ // ‖z‖ = 1}
def a (b : ℝ) : ℝ := Real.sqrt (1-b^2)
def den (b : ℝ) (z : ℂ) : ℝ := 1-b*(z^2).re
def G (b : ℝ) (z : ℂ) : Pt :=
  ((a b / den b z) • z, b*(z^2).im/den b z)
def curve (b : ℝ) (z : U) : Pt := G b z.val
def sqNorm (p : Pt) : ℝ := ‖p.1‖^2+p.2^2

lemma apos {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : 0 < a b := by
  apply Real.sqrt_pos.2
  nlinarith
lemma asq {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : (a b)^2 = 1-b^2 := by
  exact Real.sq_sqrt (by nlinarith)
lemma z2norm {z : ℂ} (hz : ‖z‖ = 1) : ‖z^2‖ = 1 := by rw [norm_pow,hz,one_pow]
lemma z2re {z : ℂ} (hz : ‖z‖ = 1) : |(z^2).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (z2norm hz).le
lemma den_bounds {b : ℝ} {z : ℂ} (hb : 0 ≤ b) (hz : ‖z‖ = 1) :
    1-b ≤ den b z ∧ den b z ≤ 1+b := by
  have hh := abs_le.mp (z2re hz)
  unfold den
  constructor <;> nlinarith [mul_nonneg hb (sub_nonneg.mpr hh.2),
    mul_nonneg hb (sub_nonneg.mpr hh.1)]
lemma denpos {b : ℝ} {z : ℂ} (hb : 0 < b) (hb1 : b < 1) (hz : ‖z‖ = 1) :
    0 < den b z := lt_of_lt_of_le (by linarith) (den_bounds hb.le hz).1
lemma unit_ne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; simp [h] at hz
lemma planar_norm {b : ℝ} {z : ℂ} (hb : 0 < b) (hb1 : b < 1) (hz : ‖z‖ = 1) :
    ‖(G b z).1‖ = a b / den b z := by
  simp [G,hz,abs_of_pos (apos hb hb1),abs_of_pos (denpos hb hb1 hz)]
lemma G_inj {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : Function.Injective (curve b) := by
  intro z w he
  have hn := congrArg (fun p : Pt => ‖p.1‖) he
  change ‖(G b z.val).1‖ = ‖(G b w.val).1‖ at hn
  rw [planar_norm hb hb1 z.property, planar_norm hb hb1 w.property] at hn
  have hh := congrArg Prod.fst he
  change (a b / den b z.val) • z.val = (a b / den b w.val) • w.val at hh
  rw [← hn] at hh
  exact Subtype.ext (smul_right_injective ℂ (ne_of_gt (div_pos (apos hb hb1) (denpos hb hb1 z.property))) hh)
lemma norm_formula {b : ℝ} {z : ℂ} (hb : 0 < b) (hb1 : b < 1) (hz : ‖z‖ = 1) :
    sqNorm (G b z) = (1+b*(z^2).re)/den b z := by
  have hsq := Complex.sq_norm (z^2)
  rw [z2norm hz, Complex.normSq_apply] at hsq
  have hd := denpos hb hb1 hz
  have ha := asq hb hb1
  unfold sqNorm
  rw [planar_norm hb hb1 hz]
  change (a b / den b z)^2+(b*(z^2).im/den b z)^2 = _
  field_simp [hd.ne', den]
  rw [ha]
  unfold den
  nlinarith [congrArg (fun x : ℝ => b^2*x) hsq]
end
end Greenspan
