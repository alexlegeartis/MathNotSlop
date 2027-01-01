import ExitBound
import Mathlib.Data.Fintype.Prod
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

/-- The probability vector of accept/reject for one proposed target.
When target=σ (equal positions), the two terms sum to 1 at σ. -/
def coin {n:ℕ} (θ:ℝ) (σ target τ:Perm n):ℝ :=
  (if τ=target then accept θ σ target else 0)+(if τ=σ then 1-accept θ σ target else 0)
def proposal {n:ℕ} (θ:ℝ) (σ:Perm n) (i j:Fin n) (τ:Perm n):ℝ :=
  coin θ σ (swapPos σ i j) τ
def kernel {n:ℕ} (θ:ℝ) (σ τ:Perm n):ℝ :=
  (∑ i:Fin n,∑ j:Fin n,proposal θ σ i j τ)/(n:ℝ)^2

def labelKernel {n:ℕ} (θ:ℝ) (σ τ:Perm n):ℝ :=
  (∑ i:Fin n,∑ j:Fin n,coin θ σ (swapLabels σ i j) τ)/(n:ℝ)^2
lemma label_kernel_eq {n:ℕ} (θ:ℝ) (σ τ:Perm n):labelKernel θ σ τ=kernel θ σ τ := by
  unfold labelKernel kernel
  congr 1
  rw [←Equiv.sum_comp σ (fun i=>∑ j:Fin n,coin θ σ (swapLabels σ i j) τ)]
  apply sum_congr rfl
  intro i hi
  rw [←Equiv.sum_comp σ (fun j=>coin θ σ (swapLabels σ (σ i) j) τ)]
  simp_rw [label_position_swap,proposal]

lemma coin_nonneg {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ target τ:Perm n):0≤coin θ σ target τ := by
  unfold coin
  have ha:=accept_nonneg hθ σ target
  have hb:=sub_nonneg.mpr (accept_le_one hθ h1 σ target)
  split_ifs <;> positivity
lemma kernel_nonneg {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ τ:Perm n):0≤kernel θ σ τ:=
  div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>coin_nonneg hθ h1 σ _ τ) (sq_nonneg _)
lemma coin_mass {n:ℕ} (θ:ℝ) (σ target:Perm n) (A:Finset (Perm n)):
    eventMass (coin θ σ target) A =
      (if target∈A then accept θ σ target else 0)+(if σ∈A then 1-accept θ σ target else 0) := by
  simp [coin,eventMass,sum_add_distrib]
lemma sum_kernel_finset {n:ℕ} (θ:ℝ) (σ:Perm n) (A:Finset (Perm n)):
    eventMass (kernel θ σ) A = (∑ i:Fin n,∑ j:Fin n,eventMass (proposal θ σ i j) A)/(n:ℝ)^2 := by
  unfold eventMass kernel
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
lemma sum_one_pair (n:ℕ) : (∑ _i:Fin n,∑ _j:Fin n,(1:ℝ))=(n:ℝ)^2 := by
  simp [pow_two]
lemma kernel_row_sum {n:ℕ} (hn:0<n) (θ:ℝ) (σ:Perm n):∑ τ:Perm n,kernel θ σ τ=1 := by
  change eventMass (kernel θ σ) univ=1
  rw [sum_kernel_finset]
  have H (i j:Fin n):eventMass (proposal θ σ i j) univ=1 := by
    change eventMass (coin θ σ (swapPos σ i j)) univ=1
    rw [coin_mass]
    simp only [mem_univ,if_true]
    ring
  simp_rw [H]
  rw [sum_one_pair]
  exact div_self (pow_ne_zero _ (by positivity))

lemma kernel_prefix_mass {n m:ℕ} (hn:0<n) (θ:ℝ) {σ:Perm n} (h:fixedPrefix m σ):
    eventMass (kernel θ σ) (prefixSet n m) = 1-escapeProbability θ m σ := by
  rw [sum_kernel_finset]
  have coin_eq (i j:Fin n):eventMass (proposal θ σ i j) (prefixSet n m)=1-exitTerm θ m σ i j := by
    change eventMass (coin θ σ (swapPos σ i j)) (prefixSet n m)=1-exitTerm θ m σ i j
    rw [coin_mass,exitTerm]
    by_cases H:fixedPrefix m (swapPos σ i j)
    · simp [mem_prefixSet,H,h]
    · simp [mem_prefixSet,H,h]
  simp_rw [coin_eq,sum_sub_distrib,sum_one_pair]
  rw [sub_div,div_self (pow_ne_zero _ (by positivity)),escapeProbability]

lemma proposal_balance {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ τ:Perm n) (i j:Fin n):
    pi θ σ*proposal θ σ i j τ = pi θ τ*proposal θ τ i j σ := by
  by_cases e:σ=τ
  · subst τ; rfl
  · have e':τ≠σ:=fun H=>e H.symm
    by_cases S:τ=swapPos σ i j
    · have R:σ=swapPos τ i j:=by rw [S,swap_twice]
      unfold proposal
      rw [←S,←R]
      simp only [coin,if_true,if_neg e,if_neg e',add_zero]
      exact stationary_accept hθ h1 σ τ
    · have R:σ≠swapPos τ i j:=by
        intro H
        apply S
        rw [H,swap_twice]
      simp [proposal,coin,S,R,e,e']
lemma kernel_balance {n:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) (σ τ:Perm n):
    pi θ σ*kernel θ σ τ=pi θ τ*kernel θ τ σ := by
  unfold kernel
  rw [mul_div_assoc',mul_div_assoc']
  congr 1
  simp_rw [mul_sum]
  exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>proposal_balance hθ h1 σ τ i j

#print axioms label_kernel_eq
#print axioms kernel_nonneg
#print axioms kernel_row_sum
#print axioms kernel_prefix_mass
#print axioms kernel_balance
end
end Footrule
