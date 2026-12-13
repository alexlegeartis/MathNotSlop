import ShortProfile
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators
namespace ErdosMultiplicity

theorem finite_primes_above (P k : ℕ) :
    ∃ s : Finset ℕ, s.card=k ∧ ∀ p∈s, p.Prime ∧ P<p := by
  let B : Set ℕ := {p | p.Prime} \ (Finset.range (P+1) : Set ℕ)
  have hB : B.Infinite := Nat.infinite_setOfPred_prime.diff (Finset.range (P+1)).finite_toSet
  obtain ⟨s,hs,hk⟩ := hB.exists_subset_card_eq k
  refine ⟨s,hk,?_⟩
  intro p hp
  have K : p∈B := hs hp
  exact ⟨K.1,by
    by_contra! h
    exact K.2 (Finset.mem_range.mpr (by omega))⟩

theorem large_auxiliary_encoding (P : ℕ) (u : Finset ℕ) :
    ∃ s : Finset ℕ, ∃ h : ℕ→ℕ,
      (∀ p∈s, p.Prime ∧ P<p) ∧ Set.InjOn h s ∧ s.image h=u := by
  classical
  obtain ⟨s,hcard,hs⟩ := finite_primes_above P u.card
  let e : s ≃ u := (Finset.equivFinOfCardEq hcard).trans (u.equivFin).symm
  let h (p : ℕ) := if hp:p∈s then (e ⟨p,hp⟩ : ℕ) else 0
  refine ⟨s,h,hs,?_,?_⟩
  · intro p hp q hq He
    change (if hp : p ∈ s then (e ⟨p,hp⟩ : ℕ) else 0) = (if hq : q ∈ s then (e ⟨q,hq⟩ : ℕ) else 0) at He
    have hp' : p ∈ s := hp
    have hq' : q ∈ s := hq
    rw [dif_pos hp',dif_pos hq'] at He
    exact congrArg Subtype.val (e.injective (Subtype.ext He))
  · ext n
    constructor
    · intro hn
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
      simpa only [h,dif_pos hp] using (e ⟨p,hp⟩).2
    · intro hn
      let p := e.symm ⟨n,hn⟩
      exact Finset.mem_image.mpr ⟨p.1,p.2,by simp [h,p]⟩

#print axioms large_auxiliary_encoding
end ErdosMultiplicity
