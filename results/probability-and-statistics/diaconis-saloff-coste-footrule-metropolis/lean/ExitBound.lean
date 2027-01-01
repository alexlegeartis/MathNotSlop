import Acceptance
import SumBound
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

/-- Probability of leaving the fixed prefix for a particular ordered
proposal, including rejection. It is zero for swaps preserving the event. -/
def exitTerm {n:ℕ} (θ:ℝ) (m:ℕ) (σ:Perm n) (i j:Fin n):ℝ :=
  if fixedPrefix m (swapPos σ i j) then 0 else accept θ σ (swapPos σ i j)
def exitCoefficient (θ:ℝ) (m:ℕ):ℝ :=
  2*(m:ℝ)*θ^2/(1-θ^2)+4*θ^2/(1-θ^2)^2
def escapeProbability {n:ℕ} (θ:ℝ) (m:ℕ) (σ:Perm n):ℝ :=
  (∑ i:Fin n,∑ j:Fin n,exitTerm θ m σ i j)/(n:ℝ)^2

def directed {n:ℕ} (r:ℝ) (m:ℕ) (σ:Perm n) (i j:Fin n):ℝ :=
  insideTerm r m i j + crossTerm r m i j + crossTerm r m i (σ j)
lemma directed_nonneg {n m:ℕ} {r:ℝ} (hr:0≤r) (σ:Perm n) (i j:Fin n):0≤directed r m σ i j :=
  add_nonneg (add_nonneg (insideTerm_nonneg hr i j) (crossTerm_nonneg hr i j)) (crossTerm_nonneg hr i (σ j))
lemma exit_symm {n m:ℕ} (θ:ℝ) (σ:Perm n) (i j:Fin n):exitTerm θ m σ i j=exitTerm θ m σ j i:=by rw [exitTerm,exitTerm,swap_symmetric]
lemma exit_le_directed {n m:ℕ} {θ:ℝ} (hθ:0<θ) {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n}
    (hij:i.val<j.val):exitTerm θ m σ i j≤directed (θ^2) m σ i j := by
  by_cases hi:i.val<m
  · have hne:i≠j:=fun e=>by subst j; omega
    have hb:=swap_not_fixed h hi hne
    rw [exitTerm,if_neg hb]
    by_cases hj:j.val<m
    · have hfix:=h j hj
      rw [accept_inside h hij hj]
      simp [directed,insideTerm,crossTerm,hi,hj,hij,hfix,not_le.mpr hj]
    · have hj':m≤j.val:=by omega
      have hv:=suffix_value h hj'
      have H:=cross_accept_bound hθ h hi hj'
      simp [directed,insideTerm,crossTerm,hi,hj,hj',hv] 
      linarith only [H]
  · have hi':m≤i.val:=by omega
    have hj':m≤j.val:=by omega
    rw [exitTerm,if_pos (suffix_swap_fixed h hi' hj')]
    exact directed_nonneg (sq_nonneg θ) σ i j
lemma exit_both {n m:ℕ} {θ:ℝ} (hθ:0<θ) {σ:Perm n} (h:fixedPrefix m σ) (i j:Fin n):
    exitTerm θ m σ i j≤directed (θ^2) m σ i j+directed (θ^2) m σ j i := by
  rcases lt_trichotomy i.val j.val with hij|hij|hij
  · exact (exit_le_directed hθ h hij).trans (le_add_of_nonneg_right (directed_nonneg (sq_nonneg θ) σ j i))
  · have E:i=j:=Fin.ext hij
    subst j
    rw [exitTerm,swap_same,if_pos h]
    exact add_nonneg (directed_nonneg (sq_nonneg θ) σ i i) (directed_nonneg (sq_nonneg θ) σ i i)
  · rw [exit_symm]
    exact (exit_le_directed hθ h hij).trans (le_add_of_nonneg_left (directed_nonneg (sq_nonneg θ) σ i j))

lemma total_directed {n m:ℕ} {r:ℝ} (hr:0≤r) (h1:r<1) (σ:Perm n):
    ∑ i:Fin n,∑ j:Fin n,directed r m σ i j ≤ (m:ℝ)*r/(1-r)+2*r/(1-r)^2 := by
  have hre (i:Fin n):∑ j:Fin n,crossTerm r m i (σ j)=∑ j:Fin n,crossTerm r m i j:=
    Equiv.sum_comp σ (crossTerm r m i)
  unfold directed
  simp_rw [sum_add_distrib,hre]
  have hI:=total_inside (n:=n) (m:=m) hr h1
  have hC:=total_cross (n:=n) (m:=m) hr h1
  calc
    _ ≤ (m:ℝ)*r/(1-r)+r/(1-r)^2+r/(1-r)^2:=add_le_add (add_le_add hI hC) hC
    _ = _ := by ring

lemma exit_sum_bound {n m:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) {σ:Perm n} (h:fixedPrefix m σ):
    ∑ i:Fin n,∑ j:Fin n,exitTerm θ m σ i j≤exitCoefficient θ m := by
  have hr:0≤θ^2:=sq_nonneg θ
  have hr1:θ^2<1:=by nlinarith [mul_pos hθ (sub_pos.mpr h1)]
  have H := sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin n)))=>
    sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin n)))=>exit_both hθ h i j))
  have hs : ∑ i:Fin n,∑ j:Fin n,directed (θ^2) m σ j i = ∑ i:Fin n,∑ j:Fin n,directed (θ^2) m σ i j := by rw [sum_comm]
  simp_rw [sum_add_distrib,hs] at H
  have hd:=total_directed (m:=m) hr hr1 σ
  unfold exitCoefficient
  calc
    _ ≤ _ := H
    _ ≤ ((m:ℝ)*θ^2/(1-θ^2)+2*θ^2/(1-θ^2)^2)+((m:ℝ)*θ^2/(1-θ^2)+2*θ^2/(1-θ^2)^2):=add_le_add hd hd
    _ = _ := by ring
lemma exit_prob_bound {n m:ℕ} {θ:ℝ} (hθ:0<θ) (h1:θ<1) {σ:Perm n} (h:fixedPrefix m σ):
    escapeProbability θ m σ ≤ exitCoefficient θ m/(n:ℝ)^2 := by
  unfold escapeProbability
  exact div_le_div_of_nonneg_right (exit_sum_bound hθ h1 h) (sq_nonneg _)
lemma exitCoefficient_nonneg {θ:ℝ} (hθ:0<θ) (h1:θ<1) (m:ℕ):0≤exitCoefficient θ m:=by
  unfold exitCoefficient
  have hr1:θ^2<1:=by nlinarith [mul_pos hθ (sub_pos.mpr h1)]
  positivity
lemma exitCoefficient_pos {θ:ℝ} (hθ:0<θ) (h1:θ<1) (m:ℕ):0<exitCoefficient θ m:=by
  unfold exitCoefficient
  have hr1:θ^2<1:=by nlinarith [mul_pos hθ (sub_pos.mpr h1)]
  positivity

#print axioms cross_accept_bound
#print axioms exit_both
#print axioms total_directed
#print axioms exit_prob_bound
end
end Footrule
