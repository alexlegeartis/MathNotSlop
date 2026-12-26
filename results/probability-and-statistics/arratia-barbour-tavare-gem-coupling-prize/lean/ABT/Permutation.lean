import ABT.Tape
import Mathlib.GroupTheory.Perm.Fin

/-! Counting uniform permutations, by contracting the first edge of the oldest cycle.
The array of lengths is padded with zeros. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

open Equiv
abbrev PermN (n : ℕ) := Perm (Fin n)
abbrev Lengths := ℕ → ℕ

/-- Convert the increasing enumeration omitting j to that omitting 0. -/
def renumber {n : ℕ} (j : Fin (n+1)) : PermN n :=
  ((finSuccAboveEquiv j).trans ((swap 0 j).subtypeEquiv
    (p := fun i ↦ i ≠ j) (q := fun i ↦ i ≠ 0) (by
      intro i
      have h : swap 0 j i = 0 ↔ i = j := by
        rw [← Equiv.eq_symm_apply]; simp
      exact (not_congr h).symm))).trans (finSuccAboveEquiv 0).symm

lemma renumber_eq {n : ℕ} (j : Fin (n+1)) (i : Fin n) :
    (renumber j i).succ = swap 0 j (j.succAbove i) := by
  rw [← Fin.zero_succAbove]
  change (finSuccAboveEquiv 0 (renumber j i)).val = _
  unfold renumber
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.subtypeEquiv_apply,
    finSuccAboveEquiv_apply]

/-- Contract the edge 0 → j by deleting j. Remaining vertices retain their order. -/
def contract {n : ℕ} (σ : PermN (n+1)) : PermN n :=
  (renumber (σ 0)).symm.permCongr (Perm.decomposeFin σ).2

lemma image_decomp {n : ℕ} (σ : PermN (n+1)) : (Perm.decomposeFin σ).1 = σ 0 := by
  obtain ⟨⟨j,τ⟩,rfl⟩ := Perm.decomposeFin.symm.surjective σ
  simp

theorem contract_eq {n : ℕ} (σ : PermN (n+1)) (i : Fin n) :
    (σ 0).succAbove (contract σ i) =
      σ (if (σ 0).succAbove i = 0 then σ 0 else (σ 0).succAbove i) := by
  let j := σ 0
  let τ := (Perm.decomposeFin σ).2
  have a : ∀ x : Fin n, σ x.succ = swap 0 j (τ x).succ := by
    intro x
    have h : Perm.decomposeFin.symm (j,τ) = σ := by
      apply Perm.decomposeFin.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (image_decomp σ).symm rfl
    rw [← Perm.decomposeFin_symm_apply_succ, h]
  have b : (renumber j i).succ = (if j.succAbove i = 0 then j else j.succAbove i) := by
    rw [renumber_eq, swap_apply_def,if_neg (Fin.succAbove_ne _ _)]
  change j.succAbove (contract σ i) = σ (if j.succAbove i = 0 then j else j.succAbove i)
  rw [← b, a]
  have c : renumber j (contract σ i) = τ (renumber j i) :=
    (renumber j).apply_symm_apply _
  rw [← c, renumber_eq, swap_apply_self]

def bump (a : Lengths) : Lengths := push (a 0 + 1) (tl a)

/-- Read cycles starting at the least unused vertex. Closing the cycle at its
first edge records a singleton, otherwise contraction shortens that cycle by one. -/
def age : (n : ℕ) → PermN n → Lengths
  | 0, _ => fun _ ↦ 0
  | n+1, σ => if σ 0 = 0 then push 1 (age n (contract σ)) else bump (age n (contract σ))

def avg (n : ℕ) (f : Lengths → ℝ) : ℝ :=
  (∑ σ : PermN n, f (age n σ)) / Fintype.card (PermN n)

@[simp] lemma avg_zero (f : Lengths → ℝ) : avg 0 f = f (fun _ ↦ 0) := by
  simp [avg,age]

lemma avg_bound {f : Lengths → ℝ} (h : ∀ a, |f a| ≤ 1) (m : ℕ) : |avg m f| ≤ 1 := by
  have hp : (0:ℝ) < Fintype.card (PermN m) := by positivity
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := (univ : Finset (PermN m)))
    (f := fun σ ↦ |f (age m σ)|) (g := fun _ ↦ (1:ℝ)) fun σ _ ↦ h _

lemma avg_succ (n : ℕ) (f : Lengths → ℝ) :
    ((n:ℝ)+1) * avg (n+1) f =
      avg n (fun a ↦ f (push 1 a)) + n * avg n (fun a ↦ f (bump a)) := by
  let g := fun (j : Fin (n+1)) (a : Lengths) ↦ if j = 0 then f (push 1 a) else f (bump a)
  let S := fun j : Fin (n+1) ↦ ∑ τ : PermN n, g j (age n τ)
  have h (j : Fin (n+1)) :
      (∑ τ : PermN n, f (age (n+1) (Perm.decomposeFin.symm (j,τ)))) = S j := by
    rw [show S j = _ from ((renumber j).symm.permCongr.sum_comp
      (fun τ ↦ g j (age n τ))).symm]
    apply sum_congr rfl
    intro τ _
    rw [age]
    simp only [contract,Perm.decomposeFin_symm_apply_zero,Equiv.apply_symm_apply,g]
    split <;> rfl
  have hs : (∑ σ : PermN (n+1), f (age (n+1) σ)) = ∑ j, S j := by
    rw [← Perm.decomposeFin.symm.sum_comp (fun σ ↦ f (age (n+1) σ)),Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ ↦ h j
  have hc : Fintype.card (PermN (n+1)) = (n+1) * Fintype.card (PermN n) := by
    rw [Fintype.card_congr (Perm.decomposeFin (n := n)),Fintype.card_prod,Fintype.card_fin]
  unfold avg
  rw [hs,hc,Fin.sum_univ_succ]
  simp [S,g]
  have hp : (0:ℝ) < Fintype.card (PermN n) := by positivity
  field_simp

/-- The first residual is uniform, and given it the remaining list has the
uniform permutation law at the residual size. -/
theorem first_cycle (m : ℕ) (f : Lengths → ℝ) :
    (m:ℝ) * avg m f =
      ∑ k ∈ range m, avg k (fun a ↦ f (push (m-k) a)) := by
  induction m generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, avg_succ, ih (fun a ↦ f (bump a)), sum_range_succ,add_comm,
      Nat.add_sub_cancel_left]
    congr 1
    apply sum_congr rfl
    intro k hk
    have h : n+1-k = n-k+1 := by have := mem_range.mp hk; omega
    simp only [h, bump,push_zero,tl_push]

lemma avg_next (m : ℕ) {f : Lengths → ℝ} (hf : ∀ a, |f a| ≤ 1) :
    avg m f = ∫ s, avg (step m s) (fun a ↦ f (push (m-step m s) a)) := by
  by_cases hm : m = 0
  · subst m
    have h : push (0:ℕ) (fun _ ↦ 0) = fun _ ↦ 0 := by funext i; cases i <;> rfl
    simp [h]
  have hp := Nat.pos_of_ne_zero hm
  let g := fun k ↦ avg k (fun a ↦ f (push (m-k) a))
  have i : Integrable (fun s ↦ g (step m s)) :=
    bounded ((measurable_of_countable g).comp (show Measurable (step m) by fun_prop)) 1
      (fun s ↦ avg_bound (f := fun a ↦ f (push (m-step m s) a)) (fun _ ↦ hf _) _)
  change avg m f = ∫ s, g (step m s)
  rw [splitU hp i,eq_div_iff (by positivity),mul_comm,first_cycle]
  refine sum_congr rfl fun k hk ↦ ?_
  simp_rw [(unmix (mem_range.mp hk) _).1]
  simp [g]

end ABT
