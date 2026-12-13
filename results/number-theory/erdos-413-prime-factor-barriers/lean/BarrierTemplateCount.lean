import BarrierVectorCRT
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
open scoped BigOperators
namespace OSP.Erdos413

open scoped Classical in
theorem occupied_template_count {P J : Type*} [Fintype P] [Fintype J] (k : ℕ) :
    (Finset.univ.filter (fun t : P → Option J => (occupied t).card = k)).card ≤
      (Fintype.card P * Fintype.card J)^k := by
  classical
  let T := Finset.univ.filter (fun t : P → Option J => (occupied t).card = k)
  let e (t : T) : Fin k ≃ (occupied t.1 : Finset P) :=
    (Finset.equivFinOfCardEq (Finset.mem_filter.mp t.2).2).symm
  let key (t : T) (i : Fin k) : P × J :=
    let p := e t i
    (p.1, (t.1 p.1).get (Finset.mem_filter.mp p.2).2)
  have hk (t : T) (p : P) (j : J) : t.1 p = some j ↔ ∃ i, key t i = (p,j) := by
    constructor
    · intro h
      let x : (occupied t.1 : Finset P) := ⟨p, by simp [occupied,h]⟩
      refine ⟨(e t).symm x, ?_⟩
      dsimp [key]
      rw [Equiv.apply_symm_apply]
      exact Prod.ext rfl (by simp [x,h])
    · rintro ⟨i,hi⟩
      have h₁ := congrArg Prod.fst hi
      have h₂ := congrArg Prod.snd hi
      have hs := Option.some_get ((Finset.mem_filter.mp (e t i).2).2)
      change ((e t i) : P) = p at h₁
      change ((t.1 ((e t i):P)).get ((Finset.mem_filter.mp (e t i).2).2)) = j at h₂
      exact (congrArg t.1 h₁.symm).trans (hs.symm.trans (congrArg some h₂))
  have hh : Function.Injective key := by
    intro t u e'
    apply Subtype.ext
    funext p
    have H (j : J) : t.1 p = some j ↔ u.1 p = some j := by rw [hk,hk,e']
    cases e1 : t.1 p with
    | some j => exact ((H j).mp e1).symm
    | none =>
        cases e2 : u.1 p with
        | none => rfl
        | some j => have hh := (H j).mpr e2; rw [e1] at hh; contradiction
  have hcard := Fintype.card_le_of_injective key hh
  simpa only [Fintype.card_coe, Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin] using hcard

#print axioms occupied_template_count
end OSP.Erdos413
