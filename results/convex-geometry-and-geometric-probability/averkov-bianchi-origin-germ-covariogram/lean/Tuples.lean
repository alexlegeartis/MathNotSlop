import Avoid
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Basic

open Submodule
theorem perturb_tuple {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 2 < Module.finrank ℝ V) {ε : ℝ} (he : 0 < ε)
    (n : ℕ) (u : Fin n → V) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ v : Fin n → V, (∀ i, ‖v i‖ = 1 ∧ dist (u i) (v i) < ε) ∧
      ∀ i j k, i < k → j < k → v k ∉ span ℝ ({v i, v j} : Set V) := by
  classical
  induction n with
  | zero => exact ⟨u, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w, hw, hsep⟩ := ih (fun i => u i.castSucc) (fun i => hu i.castSucc)
    let P := fun a : Fin n × Fin n => span ℝ ({w a.1,w a.2} : Set V)
    have hP : ∀ a, P a ≠ ⊤ := by
      intro a h
      have hh : Module.finrank ℝ (P a) ≤ 2 := by
        have hcard := Finset.card_insert_le (w a.1) ({w a.2} : Finset V)
        have hle := finrank_span_finset_le_card (R := ℝ) ({w a.1,w a.2} : Finset V)
        have hc : (({w a.1,w a.2} : Finset V) : Set V)=({w a.1,w a.2} : Set V) := by ext x; simp
        have hs := hle.trans hcard
        rw [hc] at hs
        simpa [P,Set.finrank] using hs
      rw [h,finrank_top] at hh
      exact (not_le_of_gt hd) hh
    obtain ⟨z,hz,hclose,havoid⟩ := avoid_on_sphere P hP _ (hu (Fin.last n)) he
    refine ⟨Fin.snoc w z, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using And.intro hz hclose
      | cast i => simpa using hw i
    · intro i j k
      induction i using Fin.lastCases with
      | last => intro hi; exact False.elim (not_lt_of_ge (Fin.le_last _) hi)
      | cast a =>
        induction j using Fin.lastCases with
        | last => intro _ hj; exact False.elim (not_lt_of_ge (Fin.le_last _) hj)
        | cast b =>
          induction k using Fin.lastCases with
          | last => intro _ _; simpa [P] using havoid (a,b)
          | cast c =>
            intro hi hj
            simpa using hsep a b c (Fin.castSucc_lt_castSucc_iff.mp hi)
              (Fin.castSucc_lt_castSucc_iff.mp hj)
