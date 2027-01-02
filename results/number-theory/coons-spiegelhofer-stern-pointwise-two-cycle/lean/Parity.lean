import Mathlib.Order.Filter.AtTopBot.Basic
open Filter
namespace CSS
theorem defect_parity {d : ℕ → Bool} (h : ¬ ∃ t, ∀ n≥t, d (n+1) ≠ d n) :
    ∃ t : ℕ, ∀ N : ℕ, ∃ i≥N, d (t+2*i)=d (t+2*i+1) := by
  classical
  by_cases e : ∀ N : ℕ, ∃ i≥N, d (0+2*i)=d (0+2*i+1)
  · exact ⟨0,e⟩
  obtain ⟨N,hn⟩ := not_forall.mp e
  refine ⟨1,fun M => ?_⟩
  by_contra hm
  apply h
  refine ⟨2*(N+M),fun n ht he => ?_⟩
  by_cases hp : n%2=0
  · apply hn
    refine ⟨n/2,by omega,?_⟩
    rw [show 0+2*(n/2)=n by omega]
    exact he.symm
  · apply hm
    refine ⟨n/2,by omega,?_⟩
    rw [show 1+2*(n/2)=n by omega]
    exact he.symm
def count (P : ℕ→Prop) [DecidablePred P] : ℕ→ℕ
  | 0 => 0
  | n+1 => count P n + if P n then 1 else 0
theorem count_unbounded {P : ℕ→Prop} [DecidablePred P]
    (h : ∀ N : ℕ, ∃ i≥N, P i) : Tendsto (count P) atTop atTop := by
  have hm : Monotone (count P) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [count]
    exact Nat.le_add_right _ _
  have step (k : ℕ) : ∃ n, k ≤ count P n := by
    induction k with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨i,hi,hp⟩ := h n
      exact ⟨i+1,by rw [count,if_pos hp]; exact Nat.succ_le_succ (hn.trans (hm hi))⟩
  refine tendsto_atTop.2 fun k => ?_
  obtain ⟨n,hn⟩ := step k
  exact eventually_atTop.2 ⟨n,fun i hi => hn.trans (hm hi)⟩
end CSS
