import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
noncomputable section
namespace HJ
def bracket (m : ℕ) (h e : ℝ) : ℝ := (h+e)^m-e^m
lemma bracket_nonneg (m : ℕ) {h e : ℝ} (hh : 0≤h) (he : 0≤e) :
    0≤bracket m h e := by
  unfold bracket
  exact sub_nonneg.mpr (pow_le_pow_left₀ he (by linarith) m)
lemma bracket_split (j : ℕ) (h e : ℝ) :
    bracket (j+1) h e = h*(h+e)^j + e*bracket j h e := by
  simp only [bracket, pow_succ]
  ring
lemma bracket_linear (m : ℕ) {h e : ℝ} (hh : 0≤h) (he : 0≤e) (ht : h+e≤1) :
    bracket m h e≤(m:ℝ)*h := by
  induction m with
  | zero => simp [bracket]
  | succ n ih =>
    rw [bracket_split]
    push_cast
    have H := pow_le_one₀ (show 0≤h+e by positivity) ht (n:=n)
    have h1 := mul_le_mul_of_nonneg_left H hh
    have h2 := mul_le_mul_of_nonneg_left ih he
    have h3 : e*((n:ℝ)*h)≤1*((n:ℝ)*h) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
lemma bracket_quadratic {m : ℕ} (hm : 2≤m) {h e : ℝ} (hh : 0≤h) (he : 0≤e)
    (ht : h+e≤1) : bracket m h e≤h*(h+(m:ℝ)*e) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=n+2 := ⟨m-2, by omega⟩
  have H := pow_le_one₀ (show 0≤h+e by positivity) ht (n:=n)
  have H' : (h+e)^(n+1)≤h+e := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤h+e by positivity)]
  have h1 := mul_le_mul_of_nonneg_left H' hh
  have h2 := mul_le_mul_of_nonneg_left (bracket_linear (n+1) hh he ht) he
  rw [show n+2=n+1+1 by omega,bracket_split]
  push_cast at *
  nlinarith only [h1,h2]
lemma bracket_contraction {m : ℕ} (hm : 2≤m) {h e a : ℝ}
    (hh : 0≤h) (he : 0≤e) (ht : h+e≤1) (ha : h+(m:ℝ)*e≤a) :
    bracket m h e≤a*h := by
  apply le_trans (bracket_quadratic hm hh he ht)
  simpa [mul_comm h a] using mul_le_mul_of_nonneg_left ha hh
end HJ
