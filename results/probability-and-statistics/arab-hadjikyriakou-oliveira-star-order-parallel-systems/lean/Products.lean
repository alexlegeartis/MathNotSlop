import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
namespace StarEndpoint
lemma telescope (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (h0 : u 0 = 1) (n : ℕ) :
    (∏ i ∈ range n, u (i+1) / u i) = u n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [prod_range_succ, ih, mul_div_cancel₀ _ (hu n).ne']
lemma product_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ) {n : ℕ}
    (hn : 0 < n) (hs : s.card ≤ n)
    (hf : ∀ i ∈ s, 1 - 1/(4*(n:ℝ)) ≤ f i) :
    (3:ℝ)/4 ≤ ∏ i ∈ s, f i := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 ≤ 1 - 1/(4*(n:ℝ)) := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).mpr (by linarith))
  have hs' : (s.card:ℝ) ≤ n := by exact_mod_cast hs
  calc
    _ ≤ 1 + (s.card:ℝ) * (-(1/(4*(n:ℝ)))) := by field_simp; linarith
    _ ≤ (1 + -(1/(4*(n:ℝ))) : ℝ)^s.card := one_add_mul_le_pow (by linarith) _
    _ = ∏ _i ∈ s, (1 - 1/(4*(n:ℝ))) := by rw [prod_const,sub_eq_add_neg]
    _ ≤ ∏ i ∈ s, f i := prod_le_prod (fun _ _ => h) hf
end StarEndpoint
