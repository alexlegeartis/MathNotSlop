import PathCover
import Inverse
open Filter Topology
namespace ER
open scoped Classical
lemma kappa_step (f : Path) (n : ℕ) :
    kappa f (n+1) = kappa f n + if tie f (n+1+1) then 1 else 0 := by
  have eq : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  by_cases h : tie f (n+1+1) <;> simp [kappa,eq,Finset.filter_insert,h]
lemma enumeration (f : Path) (hi : ∀ n : ℕ, ∃ t > n, tie f (t+1))
    (hz : Tendsto (fun n => (kappa f n : ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ν 0 = 0 ∧ (∀ j, kappa f (ν j) = j) ∧
      (∀ j > 0, tie f (ν j+1)) ∧
      Tendsto (fun j => (ν j:ℝ)/(j:ℝ)) atTop atTop := by
  have ex : ∀ j : ℕ, ∃ n, j ≤ kappa f n := by
    intro j
    induction j with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨t,ht,he⟩ := hi n
      cases t with
      | zero => omega
      | succ t =>
        refine ⟨t+1,?_⟩
        rw [kappa_step,if_pos he]
        exact Nat.succ_le_succ (hn.trans (kappa_mono f (by omega : n ≤ t)))
  let ν := fun j => Nat.find (ex j)
  have z : ν 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (ex 0) (Nat.zero_le (kappa f 0)))
  have pos : ∀ j > 0, kappa f (ν j) = j ∧ tie f (ν j+1) := by
    intro j hj
    have h : j ≤ kappa f (ν j) := Nat.find_spec (ex j)
    have hj' := h.trans (kappa_le f _)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (hj.trans_le hj'))
    have hp : ¬ j ≤ kappa f n := Nat.find_min (ex j) (show n < ν j by omega)
    rw [hn,kappa_step] at h ⊢
    by_cases e : tie f (n+1+1)
    · rw [if_pos e] at h ⊢; exact ⟨by omega,e⟩
    · rw [if_neg e] at h; omega
  have eq : ∀ j, kappa f (ν j) = j := by
    intro j
    cases j with
    | zero => rw [z]; exact Nat.eq_zero_of_le_zero (kappa_le f 0)
    | succ n => exact (pos _ (Nat.succ_pos n)).1
  have sm : StrictMono ν := by
    intro i j h
    by_contra! H
    have l := kappa_mono f H
    rw [eq,eq] at l
    omega
  exact ⟨ν,sm,z,eq,fun j hj => (pos j hj).2,
    inverse_count_growth _ _ eq (fun j => (Nat.find_spec (ex j)).trans (kappa_le f _)) hz⟩
end ER
