import Weight
import Mathlib.Algebra.Order.Ring.Pow
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

/-- Metropolis acceptance: the natural subtraction implements the
probability 1 for energy-lowering (or equal-energy) proposals. -/
def accept {n:ℕ} (θ:ℝ) (σ τ:Perm n):ℝ := θ^(energy τ-energy σ)
lemma accept_nonneg {n:ℕ} {θ:ℝ} (hθ:0<θ) (σ τ:Perm n):0≤accept θ σ τ:=pow_nonneg hθ.le _
lemma accept_le_one {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ τ:Perm n):accept θ σ τ≤1 :=
  pow_le_one₀ hθ.le h1.le
lemma accept_self {n:ℕ} (θ:ℝ) (σ:Perm n):accept θ σ σ=1:=by simp [accept]

lemma weighted_accept {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ τ:Perm n):
    weight θ σ*accept θ σ τ = min (weight θ σ) (weight θ τ) := by
  by_cases h:energy σ≤energy τ
  · have H:weight θ τ≤weight θ σ := pow_le_pow_of_le_one hθ.le h1.le h
    rw [min_eq_right H,weight,accept,←pow_add,Nat.add_sub_of_le h]
    rfl
  · have h':energy τ≤energy σ:=by omega
    have H:weight θ σ≤weight θ τ:=pow_le_pow_of_le_one hθ.le h1.le h'
    rw [min_eq_left H,accept,Nat.sub_eq_zero_of_le h',pow_zero,mul_one]
lemma accept_min_ratio {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ τ:Perm n):
    accept θ σ τ = min 1 (weight θ τ/weight θ σ) := by
  have hw:=weight_pos hθ σ
  have H:=weighted_accept hθ h1 σ τ
  apply (mul_left_cancel₀ hw.ne')
  rw [H,mul_min_of_nonneg _ _ hw.le,mul_one]
  congr 1
  field_simp [hw.ne']
lemma stationary_accept {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ τ:Perm n):
    pi θ σ*accept θ σ τ=pi θ τ*accept θ τ σ := by
  unfold pi
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,weighted_accept hθ h1 σ τ,
    weighted_accept hθ h1 τ σ,min_comm]

lemma accept_inside {n m:ℕ} {θ:ℝ} {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n}
    (hi:i.val<j.val) (hj:j.val<m):accept θ σ (swapPos σ i j)=(θ^2)^(j.val-i.val) := by
  rw [accept,energy_inside h hi hj,Nat.add_sub_cancel_left,pow_mul]
lemma accept_cross {n m:ℕ} {θ:ℝ} {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n}
    (hi:i.val<m) (hj:m≤j.val):accept θ σ (swapPos σ i j)=(θ^2)^(min (σ j).val j.val-i.val) := by
  rw [accept,energy_cross h hi hj,Nat.add_sub_cancel_left,pow_mul]
lemma cross_accept_bound {n m:ℕ} {θ:ℝ} (hθ:0<θ) {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n}
    (hi:i.val<m) (hj:m≤j.val):accept θ σ (swapPos σ i j) ≤ (θ^2)^((σ j).val-i.val)+(θ^2)^(j.val-i.val) := by
  rw [accept_cross h hi hj]
  rcases le_total (σ j).val j.val with hV|hV
  · rw [min_eq_left hV]
    exact le_add_of_nonneg_right (pow_nonneg (sq_nonneg θ) _)
  · rw [min_eq_right hV]
    exact le_add_of_nonneg_left (pow_nonneg (sq_nonneg θ) _)

/-- Left composition swaps labels, right composition swaps positions.
The two choices are related by the bijection (i,j)↦(σ i,σ j). -/
def swapLabels {n:ℕ} (σ:Perm n) (i j:Fin n):Perm n := σ.trans (Equiv.swap i j)
lemma label_position_swap {n:ℕ} (σ:Perm n) (i j:Fin n):
    swapLabels σ (σ i) (σ j)=swapPos σ i j := by
  ext k
  by_cases hi:k=i
  · subst k
    simp [swapLabels,swapPos]
  by_cases hj:k=j
  · subst k
    simp [swapLabels,swapPos]
  simp [swapLabels,swapPos,Equiv.swap_apply_of_ne_of_ne hi hj,
    Equiv.swap_apply_of_ne_of_ne (fun h=>hi (σ.injective h)) (fun h=>hj (σ.injective h))]

#print axioms weighted_accept
#print axioms stationary_accept
#print axioms accept_inside
#print axioms accept_cross
#print axioms label_position_swap
end
end Footrule
