import ConeAF
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

namespace SchneiderThree

noncomputable def value (m : ℕ) (A B : ℝ) : ℝ :=
  (m:ℝ)+1 + 3*m*((m:ℝ)+1)*A + ((m+1).choose 3 : ℝ)*B

theorem sharp_scalar {m : ℕ} (hm : 2 ≤ m) {A B P : ℝ} (hA : 1 ≤ A)
    (hB : (3/4:ℝ)*P ≤ B) (hP : (3/4:ℝ)*Real.pi^2 ≤ P)
    (E : Prop) (hPettyEq : P = (3/4:ℝ)*Real.pi^2 → E)
    (hEllipsoid : E → A = 1 ∧ B = (9/16:ℝ)*Real.pi^2) :
    value m 1 ((9/16:ℝ)*Real.pi^2) ≤ value m A B ∧
      (value m A B = value m 1 ((9/16:ℝ)*Real.pi^2) ↔ E) := by
  let c : ℝ := ((m+1).choose 3 : ℝ)
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast Nat.choose_pos (show 3 ≤ m+1 by omega)
  have hB0 : (9/16:ℝ)*Real.pi^2 ≤ B := by linarith
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  have hMa : 0 ≤ 3*(m:ℝ)*((m:ℝ)+1)*(A-1) := by positivity
  have H := mul_nonneg hc.le (sub_nonneg.2 hB0)
  constructor
  · unfold value
    dsimp [c] at H
    nlinarith only [H,hMa]
  · constructor
    · intro he
      have hb : B = (9/16:ℝ)*Real.pi^2 := by
        by_contra hb
        have hbs := lt_of_le_of_ne hB0 (Ne.symm hb)
        have hStrict := mul_pos hc (sub_pos.2 hbs)
        unfold value at he
        dsimp [c] at hStrict
        nlinarith only [hMa,hStrict,he]
      apply hPettyEq
      linarith
    · intro he
      rcases hEllipsoid he with ⟨rfl,rfl⟩
      rfl

theorem blaschke_scalar {m : ℕ} (hm : 2 ≤ m) {A v V P b : ℝ}
    (hA : 1 ≤ A) (hv : 0 < v) (hvV : v ≤ V) (hP : 0 < P) (hb : (3/4:ℝ)*P ≤ b) :
    value m 1 ((3/4:ℝ)*P/V^2) ≤ value m A (b/v^2) ∧
      (v < V → value m 1 ((3/4:ℝ)*P/V^2) < value m A (b/v^2)) := by
  let c : ℝ := ((m+1).choose 3 : ℝ)
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast Nat.choose_pos (show 3 ≤ m+1 by omega)
  have hV : 0 < V := hv.trans_le hvV
  have hU : (3/4:ℝ)*P/v^2 ≤ b/v^2 := div_le_div_of_nonneg_right hb (by positivity)
  have hu : (3/4:ℝ)*P/V^2 ≤ (3/4:ℝ)*P/v^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hv.le hvV _)
  have hMa : 0 ≤ 3*(m:ℝ)*((m:ℝ)+1)*(A-1) := by positivity
  constructor
  · have H := mul_nonneg hc.le (sub_nonneg.2 (hu.trans hU))
    unfold value
    dsimp [c] at H
    nlinarith only [H,hMa]
  · intro hn
    have H' : (3/4:ℝ)*P/V^2 < (3/4:ℝ)*P/v^2 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (pow_lt_pow_left₀ hn hv.le (by decide))
    have H := mul_pos hc (sub_pos.2 (H'.trans_le hU))
    unfold value
    dsimp [c] at H
    nlinarith only [H,hMa]

#print axioms sharp_scalar
#print axioms blaschke_scalar
end SchneiderThree
