import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Topology
namespace CatalanConv
lemma moment_ratio {w x b : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hb : ∀ i, 0 < b i) (H : ∀ n : ℕ, HasSum (fun j => w j * x j ^ n) (b n)) :
    Monotone (fun i => b (i+1)/b i) := by
  apply monotone_nat_of_le_succ
  intro i
  have B := H i
  have L := (((H (i+2)).mul_left (b i ^ 2)).sub
    ((H (i+1)).mul_left (2*b i*b (i+1)))).add (B.mul_left (b (i+1)^2))
  have pos : 0 ≤ b i ^ 2 * b (i+2) - 2*b i*b (i+1)*b (i+1) + b (i+1)^2*b i := by
    refine hasSum_le ?_ hasSum_zero L
    intro j
    change 0 ≤ b i ^ 2 * (w j * x j ^ (i+2)) -
      2*b i*b (i+1)*(w j * x j ^ (i+1)) + b (i+1)^2*(w j * x j ^ i)
    have h := mul_nonneg (mul_nonneg (hw j) (pow_nonneg (hx j) i))
      (sq_nonneg (b i*x j-b (i+1)))
    rw [pow_succ (x j) (i+1),pow_succ (x j) i]
    linarith
  apply (div_le_div_iff₀ (hb i) (hb (i+1))).mpr
  apply le_of_mul_le_mul_left _ (hb i)
  change b i * (b (i+1) * b (i+1)) ≤ b i * (b (i+2) * b i)
  linarith
end CatalanConv
