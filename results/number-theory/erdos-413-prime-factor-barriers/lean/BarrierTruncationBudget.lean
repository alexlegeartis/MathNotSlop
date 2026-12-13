import BarrierCRTActualError
import BarrierActualGrid
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def truncHalf (ε : ℝ) (x : ℕ) :=
  ⌈50*(1+ε)*(scaleL x)^2⌉₊

theorem trunc_budget {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop,
      100*(1+ε)*(scaleL x)^2 ≤ ((2*truncHalf ε x+1:ℕ):ℝ) ∧
      ((2*truncHalf ε x+1:ℕ):ℝ) ≤ 103*(1+ε)*(scaleL x)^2 := by
  filter_upwards [scaleL_atTop.eventually_ge_atTop 1] with x hx
  let L := scaleL x
  let A := 50*(1+ε)*L^2
  have hL : 1≤L^2 := by dsimp [L];nlinarith
  have ha : 0≤A := by dsimp [A];positivity
  have hc : A≤(⌈A⌉₊:ℝ) := Nat.le_ceil A
  have hd : (⌈A⌉₊:ℝ)<A+1 := Nat.ceil_lt_add_one ha
  have B : 1≤(1+ε)*L^2 := by nlinarith only [hL,mul_nonneg hε.le (sq_nonneg L)]
  change 100*(1+ε)*L^2 ≤ ((2*⌈A⌉₊+1:ℕ):ℝ) ∧
    ((2*⌈A⌉₊+1:ℕ):ℝ) ≤ 103*(1+ε)*L^2
  push_cast
  dsimp [A] at hc hd
  constructor <;> linarith

theorem label_total_simple {ε L : ℝ} (hε : 0<ε) (hL : 0<L) :
    ((∑ j ∈ Finset.range (numberLabels ε L), labelCount ε j : ℕ):ℝ) ≤ ε*L^2 := by
  push_cast
  calc
    _ ≤ ∑ _j ∈ Finset.range (numberLabels ε L), L := by
      apply Finset.sum_le_sum
      intro j hj
      exact (div_le_iff₀ hL).mp (floor_grid_estimate hε hL (Finset.mem_range.mp hj)).1.2 |>.trans_eq (one_mul _)
    _ = (numberLabels ε L:ℝ)*L := by simp
    _ ≤ _ := by
      unfold numberLabels
      have H := Nat.floor_le (show 0≤ε*L by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right H hL.le]

#print axioms trunc_budget
#print axioms label_total_simple
end OSP.Erdos413
