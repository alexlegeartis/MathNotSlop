import Base
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

def weight {n:ℕ} (θ:ℝ) (σ:Perm n):ℝ := θ^energy σ
def partition (n:ℕ) (θ:ℝ):ℝ := ∑ σ:Perm n,weight θ σ
def pi {n:ℕ} (θ:ℝ) (σ:Perm n):ℝ := weight θ σ/partition n θ
def prefixSet (n m:ℕ):Finset (Perm n) := univ.filter (fixedPrefix m)
def prefixWeight (n m:ℕ) (θ:ℝ):ℝ := ∑ σ∈prefixSet n m,weight θ σ
def eventMass {α:Type*} (p:α→ℝ) (A:Finset α):ℝ := ∑ x∈A,p x

lemma mem_prefixSet {n m:ℕ} {σ:Perm n}: σ∈prefixSet n m ↔ fixedPrefix m σ:=by simp [prefixSet]
lemma prefix_zero (n:ℕ):prefixSet n 0=univ:=by ext σ; simp [prefixSet,fixedPrefix]
lemma weight_pos {n:ℕ} {θ:ℝ} (hθ:0<θ) (σ:Perm n):0<weight θ σ:=pow_pos hθ _
lemma partition_pos (n:ℕ) {θ:ℝ} (hθ:0<θ):0<partition n θ:=by
  unfold partition
  exact sum_pos' (fun σ _=>(weight_pos hθ σ).le) ⟨Equiv.refl _,mem_univ _,weight_pos hθ _⟩
lemma pi_nonneg {n:ℕ} {θ:ℝ} (hθ:0<θ) (σ:Perm n):0≤pi θ σ:=
  div_nonneg (weight_pos hθ σ).le (partition_pos n hθ).le
lemma pi_sum (n:ℕ) {θ:ℝ} (hθ:0<θ):∑ σ:Perm n,pi θ σ=1:=by
  unfold pi
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,←partition,mul_inv_cancel₀ (partition_pos n hθ).ne']

/-- One additional adjacent pair can be fixed or swapped, yielding two
disjoint pieces of the preceding prefix event. Iteration replaces an
explicit enumeration of all simultaneous toggles. -/
lemma prefix_step (n k:ℕ) {θ:ℝ} (hθ:0<θ) (hk:2*(k+1)≤n):
    prefixWeight n (2*(k+1)) θ * (1+θ^2) ≤ prefixWeight n (2*k) θ := by
  let i:Fin n:=⟨2*k,by omega⟩
  let j:Fin n:=⟨2*k+1,by omega⟩
  let A:=prefixSet n (2*(k+1))
  let B:=prefixSet n (2*k)
  let C:=A.image (fun σ=>swapPos σ i j)
  have i_lt_j:i.val<j.val:=by dsimp [i,j]; omega
  have j_lt:j.val<2*(k+1):=by dsimp [j]; omega
  have hi_ne:i≠j:=fun h=>by have E:=congrArg Fin.val h; dsimp [i,j] at E; omega
  have hA:A⊆B:=by
    intro σ hσ
    exact mem_prefixSet.mpr (fixed_mono (mem_prefixSet.mp hσ) (by omega))
  have hC:C⊆B:=by
    intro τ hτ
    obtain ⟨σ,hσ,rfl⟩:=mem_image.mp hτ
    apply mem_prefixSet.mpr
    exact suffix_swap_fixed (fixed_mono (mem_prefixSet.mp hσ) (show 2*k≤2*(k+1) by omega))
      (by dsimp [i]; omega) (by dsimp [j]; omega)
  have hdis:Disjoint A C:=by
    apply disjoint_left.mpr
    intro τ hτ hTC
    obtain ⟨σ,hσ,rfl⟩:=mem_image.mp hTC
    exact (swap_not_fixed (mem_prefixSet.mp hσ) (i_lt_j.trans j_lt) hi_ne) (mem_prefixSet.mp hτ)
  have hW : ∑ τ∈C,weight θ τ = (∑ σ∈A,weight θ σ)*θ^2 := by
    rw [show C=A.image (fun σ=>swapPos σ i j) by rfl,Finset.sum_image]
    · rw [sum_mul]
      apply sum_congr rfl
      intro σ hσ
      have E:=energy_inside (mem_prefixSet.mp hσ) i_lt_j j_lt
      have H:j.val-i.val=1:=by dsimp [i,j]; omega
      rw [H] at E
      unfold weight
      rw [E,pow_add]
    · intro a ha b hb hab
      exact swap_injective i j hab
  have H := sum_le_sum_of_subset_of_nonneg (union_subset hA hC) (fun σ _ _=>(weight_pos hθ σ).le)
  rw [sum_union hdis,hW] at H
  change (∑ σ∈A,weight θ σ)*(1+θ^2) ≤ ∑ σ∈B,weight θ σ
  nlinarith only [H]

lemma prefix_power (n k:ℕ) {θ:ℝ} (hθ:0<θ) (hk:2*k≤n):
    prefixWeight n (2*k) θ * (1+θ^2)^k ≤ partition n θ := by
  induction k with
  | zero=>simp [prefixWeight,prefix_zero,partition]
  | succ k ih=>
    have hp := prefix_step n k hθ hk
    have H := mul_le_mul_of_nonneg_right hp (pow_nonneg (show 0≤1+θ^2 by positivity) k)
    calc
      _ = (prefixWeight n (2*(k+1)) θ*(1+θ^2))*(1+θ^2)^k := by rw [pow_succ]; ring
      _ ≤ prefixWeight n (2*k) θ*(1+θ^2)^k := H
      _ ≤ partition n θ := ih (by omega)

lemma pi_prefix (n k:ℕ) {θ:ℝ} (hθ:0<θ) (hk:2*k≤n):
    eventMass (pi θ) (prefixSet n (2*k)) ≤ ((1+θ^2)^k)⁻¹ := by
  have H:=prefix_power n k hθ hk
  have hz:=partition_pos n hθ
  have hp:0<(1+θ^2)^k:=by positivity
  unfold eventMass pi
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,←prefixWeight,←div_eq_mul_inv,←one_div]
  apply (div_le_div_iff₀ hz hp).mpr
  simpa using H

#print axioms partition_pos
#print axioms pi_sum
#print axioms prefix_step
#print axioms pi_prefix
end
end Footrule
