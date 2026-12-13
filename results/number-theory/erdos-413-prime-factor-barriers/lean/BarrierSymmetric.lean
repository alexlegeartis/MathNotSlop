import BarrierBonferroni
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def symTrunc {ι : Type*} (P : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ P.powerset, if t.card ≤ k then (-1 : ℝ)^t.card * (∏ p ∈ t, w p) else 0

theorem symTrunc_zero {ι : Type*} (P : Finset ι) (w : ι → ℝ) :
    symTrunc P w 0 = 1 := by
  classical
  simp [symTrunc, Nat.le_zero, Finset.card_eq_zero]

theorem symTrunc_insert {ι : Type*} [DecidableEq ι] (P : Finset ι) (a : ι) (ha : a ∉ P)
    (w : ι → ℝ) (k : ℕ) :
    symTrunc (insert a P) w (k+1) = symTrunc P w (k+1) - w a * symTrunc P w k := by
  have hdis : Disjoint P.powerset (P.powerset.image (insert a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    exact ha ((Finset.mem_powerset.mp ht) (Finset.mem_insert_self _ _))
  have hi : Set.InjOn (insert a) (P.powerset : Set (Finset ι)) := by
    intro x hx y hy he
    have hax : a ∉ x := Finset.notMem_of_mem_powerset_of_notMem hx ha
    have hay : a ∉ y := Finset.notMem_of_mem_powerset_of_notMem hy ha
    simpa [Finset.erase_insert hax, Finset.erase_insert hay] using congrArg (fun t => t.erase a) he
  unfold symTrunc
  rw [Finset.powerset_insert, Finset.sum_union hdis]
  rw [Finset.sum_image hi, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hat := Finset.notMem_of_mem_powerset_of_notMem ht ha
  rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat]
  by_cases hk : t.card ≤ k
  · simp only [hk, Nat.succ_le_succ_iff, if_true, pow_succ]
    ring
  · simp [Nat.succ_le_succ_iff, hk]

theorem symmetric_bonferroni {ι : Type*} (P : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ P, w i ∈ Set.Icc (0:ℝ) 1) :
    (∀ k : ℕ, (∏ i ∈ P, (1-w i)) ≤ symTrunc P w (2*k)) ∧
    (∀ k : ℕ, symTrunc P w (2*k+1) ≤ ∏ i ∈ P, (1-w i)) := by
  classical
  have h (s : Finset ι) (hs : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1) :
      ∃ xs : List ℝ, (∀ a ∈ xs, a ∈ Set.Icc (0:ℝ) 1) ∧
        absent xs = (∏ i ∈ s, (1-w i)) ∧
        ∀ k, truncated xs k = symTrunc s w k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp [absent], fun k => by simp [truncated, symTrunc]⟩
    | insert a s ha ih =>
        obtain ⟨xs, hx, hp, hk⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
        refine ⟨w a :: xs, ?_, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hs a (Finset.mem_insert_self _ _)
          · exact hx b hb
        · rw [absent, hp, Finset.prod_insert ha]
        · intro k
          cases k with
          | zero => simp [truncated, symTrunc_zero]
          | succ k => rw [truncated, symTrunc_insert s a ha, hk, hk]
  obtain ⟨xs, hx, hp, ht⟩ := h P hw
  simpa only [hp, ht] using weighted_bonferroni xs hx

#print axioms symmetric_bonferroni
end OSP.Erdos413
