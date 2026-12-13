import BarrierExpTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace OSP.Erdos413

theorem upper_rate_composition (Q ε δ A E T D W : ℝ)
    (hW : 0 < W) (hA : A ≤ (E+T+D)/W)
    (he : E ≤ Real.exp (-(ε/2-δ)*Q))
    (ht : T ≤ Real.exp (-(ε/2-δ)*Q))
    (hd : D ≤ Real.exp (-(ε/2-δ)*Q))
    (hw : Real.exp (-(ε/4+δ)*Q) ≤ W)
    (h3 : Real.log 3 ≤ δ*Q) :
    A ≤ Real.exp (-(ε/4-3*δ)*Q) := by
  have hc : (3:ℝ) ≤ Real.exp (δ*Q) := by
    simpa [Real.exp_log (by norm_num : (0:ℝ)<3)] using Real.exp_le_exp.mpr h3
  have hx : 0 ≤ Real.exp (-(ε/2-δ)*Q) := (Real.exp_pos _).le
  apply hA.trans
  apply (div_le_iff₀ hW).2
  calc
    E + T + D ≤ 3 * Real.exp (-(ε/2-δ)*Q) := by linarith
    _ ≤ Real.exp (δ*Q) * Real.exp (-(ε/2-δ)*Q) := mul_le_mul_of_nonneg_right hc hx
    _ = Real.exp (-(ε/4-3*δ)*Q) * Real.exp (-(ε/4+δ)*Q) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(ε/4-3*δ)*Q) * W := mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le

theorem lower_rate_composition (Q ε δ A B E T : ℝ)
    (ha : B-E-T ≤ A) (hb : Real.exp (-(ε/4+δ)*Q) ≤ B)
    (he : E ≤ Real.exp (-(ε/4+δ)*Q)/4)
    (ht : T ≤ Real.exp (-(ε/4+δ)*Q)/4)
    (h2 : Real.log 2 ≤ δ*Q) :
    Real.exp (-(ε/4+2*δ)*Q) ≤ A := by
  have hc : (2:ℝ) ≤ Real.exp (δ*Q) := by
    simpa [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr h2
  apply le_trans _ ha
  calc
    Real.exp (-(ε/4+2*δ)*Q) ≤ Real.exp (-(ε/4+δ)*Q)/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ B-E-T := by linarith

#print axioms upper_rate_composition
#print axioms lower_rate_composition
end OSP.Erdos413
