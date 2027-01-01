import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
namespace PoweredCatalan
open scoped BigOperators
open Finset
def tail (v:ℕ→ℕ) (n k:ℕ) : ℕ := ∑ j∈range (n+1), if k≤j then v j else 0
def c : ℕ→ℕ→ℕ
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => 0
  | n+1,k+1 => c n k+(k+1)*tail (c n) n (k+1)
def S (n k:ℕ) : ℕ := tail (c n) n k
def p (n:ℕ) : ℕ := S n 0

lemma tail_above (v:ℕ→ℕ) {n k:ℕ} (h:n<k) : tail v n k=0 := by
  apply sum_eq_zero
  intro j hj
  rw [if_neg]
  exact not_le_of_gt (by have := mem_range.mp hj;omega)

lemma c_support (n k:ℕ) (h:n<k) : c n k=0 := by
  induction n generalizing k with
  | zero=>simp [c,show k≠0 by omega]
  | succ n ih=>
    cases k with
    | zero=>omega
    | succ k=>
      rw [c,ih k (by omega),tail_above _ (by omega : n<k+1),mul_zero,add_zero]
lemma S_above {n k:ℕ} (h:n<k) : S n k=0 := tail_above _ h
lemma c0 (n:ℕ) : c (n+1) 0=0 := rfl
lemma S00 : S 0 0=1 := by simp [S,tail,c]
lemma S_split (n k:ℕ) : S n k=c n k+S n (k+1) := by
  by_cases hk:k≤n
  · have H (j:ℕ) : (if k≤j then c n j else 0)=(if j=k then c n k else 0)+(if k+1≤j then c n j else 0) := by
      by_cases h:j=k
      · subst j; simp
      · by_cases h':k≤j
        · have : k+1≤j := by omega
          simp [h,h',this]
        · have : ¬k+1≤j := by omega
          simp [h,h',this]
    unfold S tail
    simp_rw [H,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (by omega))]
  · rw [S_above (by omega : n<k),S_above (by omega : n<k+1),c_support n k (by omega),add_zero]
lemma S_root (n:ℕ) : S (n+1) 0=S (n+1) 1 := by rw [S_split,c0,zero_add]
lemma S_step (n k:ℕ) :
    S (n+1) (k+1)=S (n+1) (k+2)+S n k+k*S n (k+1) := by
  rw [S_split (n+1) (k+1),c]
  change c n k+(k+1)*S n (k+1)+S (n+1) (k+2)=_
  rw [S_split n k]
  ring

lemma p_sum (n:ℕ) : p n=∑ j∈range (n+1),c n j := by simp [p,S,tail]
lemma c_diag (n:ℕ) : c n n=1 := by
  induction n with
  | zero=>simp [c]
  | succ n ih=>rw [c,ih,tail_above _ (by omega : n<n+1),mul_zero,add_zero]
lemma S_diag (n:ℕ) : S n n=1 := by rw [S_split,c_diag,S_above (by omega : n<n+1),add_zero]

/-- Occurrence of the literal vincular pattern 1--23--4. -/
def Occ {n:ℕ} (π:Equiv.Perm (Fin n)) : Prop :=
  ∃ i j j' k:Fin n, i<j ∧ j.val+1=j'.val ∧ j'<k ∧ π i<π j ∧ π j<π j' ∧ π j'<π k
noncomputable def avoidCount (n:ℕ) : ℕ := by
  classical
  exact Fintype.card {π:Equiv.Perm (Fin n) // ¬Occ π}

/-- Callan 2010 §1, equation (1), with the empty case fixed by the initial data. -/
def CallanInput : Prop := ∀ n:ℕ, avoidCount n=p n
end PoweredCatalan
