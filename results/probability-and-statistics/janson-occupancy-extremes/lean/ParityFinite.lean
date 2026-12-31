import SparseLimit
open scoped BigOperators Topology
open Finset Filter Function
namespace Janson
noncomputable section

def parityW (k : ℕ) : ℝ := if k=1 then 0 else 1

theorem parity_nonneg (k : ℕ) : 0≤parityW k := by unfold parityW; split_ifs <;> norm_num

theorem parity_zero_mass_pos (n M : ℕ) : 0<Z parityW n M 0 := by
  let z : Row n M := fun _ => 0
  have hz : z∈rows n M 0 := by simp [z,rows,total]
  have hw : wt parityW z=1 := by simp [wt,z,parityW]
  unfold Z
  exact (show (0:ℝ)<1 by norm_num).trans_le (hw ▸ single_le_sum (f:=wt parityW) (fun x _ => wt_nonneg _ parity_nonneg x) hz)

theorem Zadd_pos {n M s a : ℕ} (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (hn : M<n) (ha : 0<a)
    (hwa : 0<w a) (hs : s+a≤M) (hz : 0<Z w n M s) : 0<Z w n M (s+a) := by
  let k : Fin (M+1) := ⟨a,by omega⟩
  have hk : k≠0 := by intro hf; have E := congrArg Fin.val hf; exact ha.ne' E
  have H := recurrence k hk w hw hs (n:=n) (s:=s)
  change ((n:ℝ)-(M:ℝ))*Z w n M s*w a≤(M:ℝ)*Z w n M (s+a)*w 0 at H
  have hleft : 0<((n:ℝ)-(M:ℝ))*Z w n M s*w a := mul_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hn)) hz) hwa
  by_contra! h
  have Hright : (M:ℝ)*Z w n M (s+a)*w 0≤0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (hw 0)
  exact (not_lt_of_ge (H.trans Hright)) hleft

theorem parity_even_mass_pos {n M j : ℕ} (hn : M<n) (hj : 2*j≤M) : 0<Z parityW n M (2*j) := by
  induction j with
  | zero => simpa using parity_zero_mass_pos n M
  | succ j ih =>
    rw [Nat.mul_succ]
    exact Zadd_pos parityW parity_nonneg hn (by decide : 0<2) (by norm_num [parityW]) (by rw [Nat.mul_succ] at hj; exact hj)
      (ih (by omega))

theorem parity_odd_mass_pos {n M j : ℕ} (hn : M<n) (hj : 2*j+3≤M) : 0<Z parityW n M (2*j+3) :=
  Zadd_pos parityW parity_nonneg hn (by decide : 0<3) (by norm_num [parityW]) hj (parity_even_mass_pos hn (by omega))

theorem parity_zero_if_low {n M j : ℕ} (x : Row n M) (h : total x=2*j+3)
    (hl : ¬∃ i : Fin n,3≤(x i).val) : wt parityW x=0 := by
  classical
  by_contra hz
  have H (i : Fin n) : (x i).val≠1 := by
    intro hi
    apply hz
    unfold wt
    rw [← prod_erase_mul _ _ (mem_univ i),hi]
    simp [parityW]
  have E : 2∣total x := by
    unfold total
    apply Finset.dvd_sum
    intro i hi
    have H' : (x i).val<3 := lt_of_not_ge (fun hh => hl ⟨i,hh⟩)
    have hne := H i
    have hc : (x i).val=0∨(x i).val=2 := by omega
    rcases hc with h0|h2
    · simp [h0]
    · simp [h2]
  rw [h] at E
  omega

theorem parity_alloc_max (n j : ℕ) (hn : 2*j+3<n) :
    maxProb parityW n (2*j+3) 3=1 := by
  have hz : 0<Z parityW n (2*j+3) (2*j+3) := parity_odd_mass_pos hn le_rfl
  unfold maxProb
  have H : maxW parityW n (2*j+3) 3=Z parityW n (2*j+3) (2*j+3) := by
    unfold maxW Z
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases h : ∃ i : Fin n,3≤(x i).val
    · simp [h]
    · simp [h,parity_zero_if_low x (mem_filter.mp hx).2 h]
  rw [H,div_self hz.ne']
end
end Janson

