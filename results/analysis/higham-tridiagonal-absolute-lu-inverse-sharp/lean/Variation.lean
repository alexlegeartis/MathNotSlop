import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
namespace SignedVar
noncomputable def G (x : ℝ) := 1/(1-x)
lemma mono {x y : ℝ} (h : x ≤ y) (hy : y < 1) : G x ≤ G y :=
  one_div_le_one_div_of_le (by linarith) (by linarith)
lemma inc {x y p q : ℝ} (hx : x ≤ p) (hy : y ≤ q) (hp : p ≤ q)
    (hq : q < 1) (hd : y-x ≤ q-p) :
    |G y-G x| + G y-G x ≤ 2*(G q-G p) := by
  rcases le_total y x with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (mono h (by linarith)))]
    linarith [mono hp hq]
  rw [abs_of_nonneg (sub_nonneg.mpr (mono h (by linarith)))]
  have eq (a b : ℝ) (ha : a < 1) (hb : b < 1) :
      G b-G a = (b-a)/((1-a)*(1-b)) := by
    have h1 : 0 < 1-a := by linarith
    have h2 : 0 < 1-b := by linarith
    unfold G; field_simp; ring
  have H : G y-G x ≤ G q-G p := by
    rw [eq x y (by linarith) (by linarith),eq p q (by linarith) hq]
    exact div_le_div₀ (sub_nonneg.mpr hp) hd
      (mul_pos (by linarith) (by linarith))
      (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  linarith

theorem variation (r V : ℕ → ℝ) (n : ℕ) (h0 : |r 0| ≤ V 0)
    (hv : ∀ i < n, |r (i+1)-r i| ≤ V (i+1)-V i) (hn : V n < 1) :
    G (r 0) + (∑ i ∈ range n, |G (r (i+1))-G (r i)|) ≤ 3*G (r n) := by
  let P (i : ℕ) := (V i+r i)/2
  have bd (i : ℕ) (hi : i ≤ n) : r i ≤ V i := by
    induction i with
    | zero => exact (le_abs_self _).trans h0
    | succ i ih => linarith [ih (by omega), (abs_le.mp (hv i hi)).2]
  have pb (i : ℕ) (hi : i ≤ n) : r i ≤ P i := by unfold P; linarith [bd i hi]
  have step (i : ℕ) (hi : i < n) :
      P i ≤ P (i+1) ∧ r (i+1)-r i ≤ P (i+1)-P i := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hv i hi)
    unfold P
    constructor <;> linarith
  have last : P n < 1 := by unfold P; linarith [bd n le_rfl]
  have lt (i : ℕ) (hi : i ≤ n) : P i < 1 := by
    suffices h : P i ≤ P n from h.trans_lt last
    have aux (j : ℕ) (hj : i ≤ j) (hu : j ≤ n) : P i ≤ P j := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (step j hu).1
    exact aux n hi le_rfl
  have aux (i : ℕ) (hi : i ≤ n) :
      G (r 0) + (∑ j ∈ range i, |G (r (j+1))-G (r j)|) + G (r i) ≤ 2*G (P i) := by
    induction i with
    | zero =>
      rw [sum_range_zero]
      linarith [mono (pb 0 hi) (lt 0 hi)]
    | succ i ih =>
      rw [sum_range_succ]
      have h := inc (pb i (by omega)) (pb (i+1) hi) (step i hi).1 (lt _ hi) (step i hi).2
      linarith [ih (by omega)]
  have h : G (P n) ≤ 2*G (r n) := by
    have h1 : 0 < 1-P n := by linarith
    have h2 : 0 < 1-r n := by linarith [bd n le_rfl]
    unfold G
    field_simp
    unfold P
    linarith
  linarith [aux n le_rfl]
end SignedVar
