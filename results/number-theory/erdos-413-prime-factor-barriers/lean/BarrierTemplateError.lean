import BarrierLowerAssembly
import BarrierCRTCount
import BarrierVectorCount
open scoped BigOperators
namespace OSP.Erdos413

theorem template_transfer_error {P J : Type*} [Fintype P] [Fintype J] [DecidableEq J]
    (counts : J → ℕ) (y r : ℕ) (hy : Fintype.card P ≤ y)
    (hy0 : 1 ≤ Fintype.card J*y) :
    (∑ t ∈ templates (P:=P) counts,
      ∑ s ∈ (vacant t).powerset, if s.card ≤ r then
        ∏ _p ∈ s, (Fintype.card J:ℝ) else 0) ≤
    ((r+1:ℕ):ℝ)*((Fintype.card J:ℝ)*(y:ℝ))^((∑ j, counts j)+r) := by
  classical
  let m := Fintype.card J
  let K := ∑ j, counts j
  let T := templates (P:=P) counts
  change (∑ t ∈ T, ∑ s ∈ (vacant t).powerset, if s.card ≤ r then
      ∏ _p ∈ s, (m:ℝ) else 0) ≤ ((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^(K+r)
  have he (t : P → Option J) :
      (∑ s ∈ (vacant t).powerset, if s.card ≤ r then ∏ _p ∈ s,(m:ℝ) else 0) ≤
        ((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^r := by
    have Hc : (vacant t).card≤y := (Finset.card_le_univ _).trans hy
    have H := bounded_residue_patterns (vacant t) m y r Hc hy0
    simp only [Finset.prod_const]
    exact_mod_cast H
  have hc : (T.card:ℝ) ≤ ((m:ℝ)*(y:ℝ))^K := by
    have H := exact_vector_template_count (P:=P) counts
    have J : Fintype.card P*m ≤ m*y := by
      rw [mul_comm (Fintype.card P) m]
      exact Nat.mul_le_mul_left m hy
    exact_mod_cast H.trans (Nat.pow_le_pow_left J K)
  calc
    _ ≤ ∑ _t ∈ T, ((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^r :=
      Finset.sum_le_sum fun t _ => he t
    _ = (T.card:ℝ)*(((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^r) := by simp
    _ ≤ ((m:ℝ)*(y:ℝ))^K*(((r+1:ℕ):ℝ)*((m:ℝ)*(y:ℝ))^r) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_add]; ring

#print axioms template_transfer_error
end OSP.Erdos413
