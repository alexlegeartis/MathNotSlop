import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
namespace RS
noncomputable section
-- Expected powers starting at displacement x, n centered steps still to take.
def run (q : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n+1, x => (1-q)*run q f n (x-q) + q*run q f n (x+1-q)

lemma run_two (q : ℝ) (n : ℕ) (x : ℝ) :
    run q (fun t => t^2) n x = x^2 + (n:ℝ)*q*(1-q) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [run, ih, ih, Nat.cast_succ]; ring

lemma run_three (q : ℝ) (n : ℕ) (x : ℝ) :
    run q (fun t => t^3) n x = x^3 + (n:ℝ)*q*(1-q)*(3*x+1-2*q) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [run, ih, ih, Nat.cast_succ]; ring

lemma run_four (q : ℝ) (n : ℕ) (x : ℝ) :
    run q (fun t => t^4) n x = x^4 + (n:ℝ)*q*(1-q)*
      (6*x^2+4*x*(1-2*q)+1-6*q*(1-q)) + 3*((n:ℝ)*q*(1-q))^2 := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [run, ih, ih, Nat.cast_succ]; ring
end
end RS
