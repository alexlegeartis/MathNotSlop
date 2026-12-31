import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace BN

def pWitness : Nat := 2114*29
noncomputable def lowerSlope : ℝ := 16918/1000
noncomputable def upperSlope : ℝ := 1691/100

theorem upperSlope_pos : 0<upperSlope := by norm_num [upperSlope]
theorem lowerSlope_pos : 0<lowerSlope := by norm_num [lowerSlope]

theorem power_gap : 2*upperSlope^pWitness < (1/100000000 : ℝ)*lowerSlope^pWitness := by
  let r : ℝ := 8/16910
  have H := one_add_mul_le_pow (a:=r) (by dsimp [r]; norm_num : -2≤r) 2114
  have H₂ : (2:ℝ)<(1+r)^2114 := lt_of_lt_of_le (by dsimp [r]; norm_num) H
  have H₃ : (2:ℝ)^29<((1+r)^2114)^29 :=
    pow_lt_pow_left₀ H₂ (by norm_num) (by decide)
  rw [← pow_mul] at H₃
  change (2:ℝ)^29 < (1+r)^pWitness at H₃
  have H₄ : (200000000:ℝ)<(1+r)^pWitness :=
    lt_trans (by norm_num) H₃
  have he : 1+r=lowerSlope/upperSlope := by norm_num [r,lowerSlope,upperSlope]
  rw [he,div_pow] at H₄
  have hp : 0<upperSlope^pWitness := pow_pos upperSlope_pos _
  have H₅ := (lt_div_iff₀ hp).mp H₄
  have H₆ := mul_lt_mul_of_pos_left H₅ (show 0<(1/100000000 : ℝ) by norm_num)
  have hec : (1/100000000 : ℝ)*200000000=2 := by norm_num
  rw [← mul_assoc,hec] at H₆
  exact H₆

theorem witnessPhi_strict : StrictMonoOn (fun t : ℝ => t^pWitness) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact pow_lt_pow_left₀ hxy hx (by decide : pWitness≠0)

theorem witnessPhi_convex : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t^pWitness) :=
  convexOn_pow pWitness

#print axioms power_gap
#print axioms witnessPhi_convex
end BN
