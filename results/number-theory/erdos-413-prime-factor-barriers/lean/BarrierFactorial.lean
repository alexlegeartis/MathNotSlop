import BarrierTail
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace OSP.Erdos413

private theorem binomial_two_terms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    b^(k+1) + (k+1 : ℕ)*a*b^k ≤ (a+b)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
    rw [← pow_succ] at h
    have hp : 0 ≤ (k+1 : ℕ)*a*a*b^k := by positivity
    push_cast at h hp ⊢
    rw [show k+1+1=k+1+1 by rfl, pow_succ b (k+1), pow_succ b k]
    rw [pow_succ b k] at h
    nlinarith only [h,hp]

theorem factorial_esym_le_pow (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p∈s, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * (∑ t∈s.powersetCard k, ∏ p∈t,w p) ≤ (∑ p∈s,w p)^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < k+1)]
  | @insert a s ha ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ha0 := hw a (Finset.mem_insert_self a s)
      have hs0 p (hp : p ∈ s) := hw p (Finset.mem_insert_of_mem hp)
      have hsum0 : 0 ≤ ∑ p∈s,w p := Finset.sum_nonneg hs0
      rw [Finset.powersetCard_succ_insert ha k, Finset.sum_union]
      · rw [Finset.sum_insert ha]
        have hnot (t : Finset ℕ) (ht : t∈s.powersetCard k) : a∉t :=
          fun hh => ha ((Finset.mem_powersetCard.mp ht).1 hh)
        rw [Finset.sum_image (fun t ht u hu h => by
          have e := congrArg (fun s : Finset ℕ => s.erase a) h
          simpa [Finset.erase_insert, hnot t ht, hnot u hu] using e)]
        have hprod : (∑ t∈s.powersetCard k, ∏ p∈insert a t,w p) =
              w a * (∑ t∈s.powersetCard k, ∏ p∈t,w p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t ht => Finset.prod_insert (hnot t ht))
        rw [hprod]
        have h1 := ih hs0 (k+1)
        have h2 := mul_le_mul_of_nonneg_left (ih hs0 k)
          (show 0 ≤ (k+1 : ℕ) * w a by positivity)
        have h3 := binomial_two_terms ha0 hsum0 k
        rw [Nat.factorial_succ,Nat.cast_mul] at h1 ⊢
        push_cast at h1 h2 h3 ⊢
        nlinarith only [h1,h2,h3]
      · apply Finset.disjoint_left.mpr
        intro t ht hmap
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hmap
        exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a u))

#print axioms factorial_esym_le_pow
end OSP.Erdos413
