import Base
noncomputable section
namespace BL
variable {m : ℕ} (hm : 2≤m)
def nxt (j : Cap (Fin m)) : Cap (Fin m) :=
  if h : j.1.val+1<m then (⟨j.1.val+1,h⟩,j.2) else (⟨0,by omega⟩,!j.2)
def prv (j : Cap (Fin m)) : Cap (Fin m) :=
  if h : 0<j.1.val then (⟨j.1.val-1,by omega⟩,j.2) else (⟨m-1,by omega⟩,!j.2)
lemma nxt_prv (j : Cap (Fin m)) : nxt hm (prv hm j)=j := by
  rcases j with ⟨⟨i,hi⟩,s⟩
  unfold prv nxt
  by_cases h : 0<i
  · simp [h,hi,show i-1+1=i by omega]
  · simp [h,show ¬(m-1+1<m) by omega,show i=0 by omega]
lemma prv_nxt (j : Cap (Fin m)) : prv hm (nxt hm j)=j := by
  rcases j with ⟨⟨i,hi⟩,s⟩
  unfold prv nxt
  by_cases h : i+1<m
  · simp [h]
  · simp [h,show m-1=i by omega]
def cycle : Equiv.Perm (Cap (Fin m)) where
  toFun := nxt hm
  invFun := prv hm
  left_inv := prv_nxt hm
  right_inv := nxt_prv hm
lemma cycle_opp (j : Cap (Fin m)) : cycle hm (opp j)=opp (cycle hm j) := by
  rcases j with ⟨i,s⟩; simp [cycle,nxt,opp]; split <;> simp
lemma cycle_ne (j : Cap (Fin m)) : cycle hm j≠j := by
  rcases j with ⟨⟨i,hi⟩,s⟩
  change nxt hm _ ≠ _
  simp [nxt]
  split <;> simp_all <;> omega
lemma cycle_two_ne (j : Cap (Fin m)) : cycle hm (cycle hm j) ≠ j := by
  rcases j with ⟨⟨i,hi⟩,s⟩
  change nxt hm (nxt hm _) ≠ _
  unfold nxt
  by_cases h : i+1<m
  · simp [h]; split <;> simp_all <;> omega
  · simp [h,show 1<m by omega]
end BL
