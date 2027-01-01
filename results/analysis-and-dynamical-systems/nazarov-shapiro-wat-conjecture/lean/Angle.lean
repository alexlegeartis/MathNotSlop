import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Real
namespace DiskEscape
noncomputable def chord (d : ℝ) : ℂ := 1 - Complex.exp ((d:ℂ)*Complex.I)
lemma chord_pos {d : ℝ} (hd : 0 < d) (hu : d < 2*π) :
    Complex.arg (chord d) = d/2-π/2 ∧ 0 < (chord d).re := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < d/2 by linarith) (by linarith)
  have hc : Real.cos d = 1 - 2*Real.sin (d/2)^2 := by
    have h := Real.cos_two_mul_eq_one_sub (d/2); rw [show 2*(d/2)=d by ring] at h; exact h
  have ht : Real.sin d = 2*Real.sin (d/2)*Real.cos (d/2) := by
    have h := Real.sin_two_mul (d/2); rw [show 2*(d/2)=d by ring] at h; exact h
  constructor
  · have he : chord d = ((2*Real.sin (d/2):ℝ):ℂ) *
        (Complex.cos ((d/2-π/2:ℝ):ℂ) + Complex.sin ((d/2-π/2:ℝ):ℂ)*Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      apply Complex.ext <;>
        simp only [chord, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hc, ht] <;> ring
    rw [he]
    exact Complex.arg_mul_cos_add_sin_mul_I (by linarith : 0 < 2*Real.sin (d/2))
      (θ := d/2-π/2) ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  · rw [chord, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, hc]
    nlinarith [sq_pos_of_pos hs]
lemma chord_neg {d : ℝ} (hl : -2*π < d) (hd : d < 0) :
    Complex.arg (chord d) = d/2+π/2 ∧ 0 < (chord d).re := by
  have H := chord_pos (d := d+2*π) (by linarith) (by linarith)
  have he : chord (d+2*π) = chord d := by
    unfold chord
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [he, show (d+2*π)/2-π/2 = d/2+π/2 by ring] at H
  exact H
lemma arg_cont {z : ℂ} (h : 0 < z.re) : ContinuousAt Complex.arg z :=
  Complex.continuousAt_arg (Or.inl h)
end DiskEscape
