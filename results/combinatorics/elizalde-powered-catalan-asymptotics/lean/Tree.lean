import Count
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace PoweredCatalan
open scoped BigOperators
open Finset

/-- Number of continuations from a label j, with n further steps. -/
def g : ℕ→ℕ→ℕ
  | 0,_ => 1
  | n+1,j => g n (j+1)+∑ i∈range (j+1),i*g n i

def dot (n m:ℕ) : ℕ := ∑ k∈range (n+1),c n k*g m k
lemma dot0 (m:ℕ) : dot 0 m=g m 0 := by simp [dot,c]
lemma dot_m0 (n:ℕ) : dot n 0=p n := by simp [dot,g,p_sum]

lemma sum_extend (n j:ℕ) (h:j≤n) (f:ℕ→ℕ) :
    (∑ i∈range (j+1),f i)=∑ i∈range (n+1),if i≤j then f i else 0 := by
  rw [←sum_filter]
  congr 1
  ext i
  simp only [mem_range,mem_filter]
  omega

lemma shift_dot (n m:ℕ) : dot (n+1) m=dot n (m+1) := by
  have H (j:ℕ) (hj:j∈range (n+1)) :
      (∑ i∈range (j+1),i*g m i)=∑ i∈range (n+1),if i≤j then i*g m i else 0 :=
    sum_extend n j (by have := mem_range.mp hj;omega) _
  have E : (∑ j∈range (n+1),c n j*(∑ i∈range (j+1),i*g m i)) =
      ∑ i∈range (n+1),i*g m i*S n i := by
    calc
      _ = ∑ j∈range (n+1),c n j*(∑ i∈range (n+1),if i≤j then i*g m i else 0) := by
        apply sum_congr rfl;intro j hj;rw [H j hj]
      _ = ∑ i∈range (n+1), (i*g m i)*(∑ j∈range (n+1),if i≤j then c n j else 0) := by
        simp_rw [mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro j _
        split_ifs <;> ring
      _ = _ := rfl
  unfold dot
  rw [sum_range_succ']
  simp only [c0,zero_mul,add_zero]
  have F (k:ℕ) : c (n+1) (k+1)*g m (k+1)=c n k*g m (k+1)+(k+1)*g m (k+1)*S n (k+1) := by
    change (c n k+(k+1)*S n (k+1))*g m (k+1)=_
    ring
  simp_rw [F,g,mul_add,sum_add_distrib]
  rw [E]
  have F' : (∑ k∈range (n+1),(k+1)*g m (k+1)*S n (k+1))=
      ∑ i∈range (n+1),i*g m i*S n i := by
    have H₁ : (∑ i∈range (n+2),i*g m i*S n i)=∑ k∈range (n+1),(k+1)*g m (k+1)*S n (k+1) := by
      rw [sum_range_succ'];simp
    have H₂ : (∑ i∈range (n+2),i*g m i*S n i)=∑ i∈range (n+1),i*g m i*S n i := by
      rw [sum_range_succ,S_above (by omega : n<n+1),mul_zero,add_zero]
    exact H₁.symm.trans H₂
  rw [F']

lemma backward_eq (n m:ℕ) : dot n m=dot 0 (n+m) := by
  induction n generalizing m with
  | zero=>simp
  | succ n ih=> rw [shift_dot,ih];congr 1;omega
theorem p_eq_g (n:ℕ) : p n=g n 0 := by
  rw [←dot_m0,backward_eq,dot0,add_zero]
theorem p_succ_eq_g (n:ℕ) : p (n+1)=g n 1 := by rw [p_eq_g,g];simp
end PoweredCatalan
