import Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Pullback
lemma segment {n : ℕ} {p u v : Fin n → ℝ} {a b c s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (ht : s < 1)
    (e : c • (Fin.cons (1:ℝ) p : Fin (n+1) → ℝ) =
      (s*a) • (Fin.cons (1:ℝ) u : Fin (n+1) → ℝ) +
      ((1-s)*b) • (Fin.cons (1:ℝ) v : Fin (n+1) → ℝ)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ p = r • u + (1-r) • v := by
  have E := congrFun e 0
  simp only [Pi.smul_apply, Pi.add_apply, Fin.cons_zero, smul_eq_mul, mul_one] at E
  refine ⟨s*a/c, div_pos (mul_pos hs ha) hc, (div_lt_one hc).2 ?_, ?_⟩
  · linarith [mul_pos (sub_pos.mpr ht) hb]
  · funext i
    have H := congrFun e i.succ
    simp only [Pi.smul_apply, Pi.add_apply, Fin.cons_succ, smul_eq_mul] at H ⊢
    have A : c * (s*a/c) = s*a := mul_div_cancel₀ _ hc.ne'
    have B : c * (1-s*a/c) = (1-s)*b := by rw [mul_sub,mul_one,A]; linarith
    apply mul_left_cancel₀ hc.ne'
    rw [H,mul_add c,← mul_assoc c, A,← mul_assoc c, B]
end Pullback
