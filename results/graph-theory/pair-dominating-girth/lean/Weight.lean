import Lists
open scoped BigOperators
namespace PDG
open Finset

def S (k h:ℕ):ℕ:=∑j∈range h,k^j
def A (k h:ℕ):ℕ:=∑j∈range h,(h-j)*k^j

lemma S_succ (k h:ℕ):S k (h+1)=S k h+k^h:=by simp [S,Finset.sum_range_succ]

lemma A_succ (k h:ℕ):A k (h+1)=A k h+S k (h+1):=by
  unfold A S
  rw [Finset.sum_range_succ (f:=fun j=>(h+1-j)*k^j),Finset.sum_range_succ (f:=fun j=>k^j)]
  have E:∑j∈range h,(h+1-j)*k^j=∑j∈range h,((h-j)*k^j+k^j):=by
    apply Finset.sum_congr rfl
    intro j hj
    have H:j<h:=Finset.mem_range.mp hj
    rw [show h+1-j=h-j+1 by omega,Nat.add_mul,one_mul]
  rw [E,Finset.sum_add_distrib]
  simp [Nat.add_assoc]

lemma two_pow_le_next {k h:ℕ} (hk:2≤k):2*k^h≤k^(h+1):=by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hk

lemma S_bound {k:ℕ} (hk:2≤k) (h:ℕ):S k h+1≤k^h:=by
  induction h with
  | zero=>simp [S]
  | succ h ih=>
    rw [S_succ]
    have T:=two_pow_le_next (h:=h) hk
    omega

lemma M_bound {k h:ℕ} (hk:2≤k):M k h≤2*k^h:=by
  have E:M k h=S k h+k^h:=S_succ k h
  have B:=S_bound hk h
  omega

lemma A_bound {k:ℕ} (hk:2≤k) (h:ℕ):A k h≤2*k^h:=by
  induction h with
  | zero=>simp [A]
  | succ h ih=>
    rw [A_succ]
    have T:=two_pow_le_next (h:=h) hk
    have B:=S_bound hk (h+1)
    omega

lemma weighted_bound {k h:ℕ} (hk:2≤k):
    ∑j∈range h,(h-j+3)*k^j≤5*k^h:=by
  simp only [Nat.add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  change A k h+3*S k h≤5*k^h
  have HA:=A_bound hk h
  have HS:=S_bound hk h
  omega

end PDG
