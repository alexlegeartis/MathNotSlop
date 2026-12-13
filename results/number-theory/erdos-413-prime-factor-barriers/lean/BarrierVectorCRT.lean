import BarrierVectors
import BarrierTemplate
open scoped BigOperators
namespace OSP.Erdos413

open scoped Classical in
noncomputable def occupied {P J : Type*} [Fintype P] (t : P → Option J) : Finset P :=
  Finset.univ.filter (fun p => (t p).isSome)
open scoped Classical in
noncomputable def vacant {P J : Type*} [Fintype P] (t : P → Option J) : Finset P :=
  Finset.univ.filter (fun p => (t p).isNone)

theorem present_absent {P J : Type*} [Fintype P] [DecidableEq P] (t : P → Option J) :
    Disjoint (occupied t) (vacant t) := by
  classical
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  have a := (Finset.mem_filter.mp h₁).2
  have b := (Finset.mem_filter.mp h₂).2
  cases h : t p <;> simp [h] at a b

open scoped Classical in
theorem template_matches_residues {P J : Type*} [Fintype P] [DecidableEq J]
    (t : P → Option J) (label : P → ℕ → Option J) (rep : P → J → ℕ)
    (code : ∀ p r j, label p r = some j ↔ r = rep p j)
    (q : P → ℕ) (n : ℕ) (hn : ∀ p, 0 < q p) :
    (fun p => label p (n % q p)) = t ↔
      (∀ p ∈ occupied t, n % q p = ((t p).map (rep p)).getD 0) ∧
      (∀ p ∈ vacant t, n % q p ∉ (Finset.range (q p)).filter
        (fun r => (label p r).isSome)) := by
  constructor
  · intro h
    constructor
    · intro p hp
      have hh := congrFun h p
      have hsome := (Finset.mem_filter.mp hp).2
      cases he : t p with
      | none => simp [he] at hsome
      | some j =>
          rw [he] at hh
          simpa [he] using (code p (n % q p) j).mp hh
    · intro p hp hf
      have hnone := (Finset.mem_filter.mp hp).2
      have hsome := (Finset.mem_filter.mp hf).2
      have hh := congrFun h p
      rw [hh] at hsome
      cases he : t p <;> simp [he] at hnone hsome
  · rintro ⟨h0,h1⟩
    funext p
    cases he : t p with
    | none =>
        have hp : p ∈ vacant t := by simp [vacant,he]
        have hh := h1 p hp
        have hnq : n % q p < q p := Nat.mod_lt n (hn p)
        cases ht : label p (n % q p) with
        | none => rfl
        | some j => exact False.elim (hh (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hnq, by simp [ht]⟩))
    | some j =>
        have hp : p ∈ occupied t := by simp [occupied,he]
        apply (code p (n % q p) j).2
        simpa [he] using h0 p hp

#print axioms template_matches_residues
end OSP.Erdos413
