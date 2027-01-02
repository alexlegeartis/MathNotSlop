import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
namespace Blockwise
open Finset
theorem prescribed {n : ℕ} {ι : Type*} [Fintype ι]
    (X Y : ι → Finset (Fin n)) (hd : (Set.univ : Set ι).PairwiseDisjoint X)
    (S : Finset (Equiv.Perm (Fin n)))
    (hs : ∀ p ∈ S, ∀ i, (X i).image p = Y i) :
    S.card ≤ (∏ i, (X i).card.factorial) * (n - ∑ i, (X i).card).factorial := by
  classical
  by_cases hh : S.Nonempty
  · obtain ⟨p₀,h₀⟩ := hh
    let U := (univ.biUnion X)ᶜ
    let W := (univ.biUnion Y)ᶜ
    have hx (p : ↥S) (i : ι) (x : Fin n) : x ∈ X i ↔ p.val x ∈ Y i := by
      rw [←hs p.val p.property i]
      constructor
      · exact fun h => mem_image_of_mem p.val h
      ·
        intro h
        obtain ⟨z,hz,e⟩ := mem_image.mp h
        exact p.val.injective e ▸ hz
    have hu (p : ↥S) (x : Fin n) : x ∈ U ↔ p.val x ∈ W := by
      simp only [U,W,mem_compl,mem_biUnion,mem_univ,true_and]
      exact not_congr (exists_congr (fun i => hx p i x))
    let a (p : ↥S) (i : ι) : ↥(X i) ≃ ↥(Y i) := p.val.subtypeEquiv (hx p i)
    let b (p : ↥S) : ↥U ≃ ↥W := p.val.subtypeEquiv (hu p)
    let f (p : ↥S) := (a p, b p)
    have inj : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases m : x ∈ U
      · have eq : b p = b q := congrArg Prod.snd he
        exact congrArg (fun g : ↥U ≃ ↥W => (g ⟨x,m⟩).val) eq
      have hmem : x ∈ univ.biUnion X := by simpa [U] using m
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hmem
      have eq : a p i = a q i := congrFun (congrArg Prod.fst he) i
      exact congrArg (fun g : ↥(X i) ≃ ↥(Y i) => (g ⟨x,hi⟩).val) eq
    have hcard : U.card = n - ∑ i, (X i).card := by
      unfold U
      rw [card_compl,Fintype.card_fin,card_biUnion (by simpa using hd)]
    have ca (i : ι) : Fintype.card (↥(X i) ≃ ↥(Y i)) = (X i).card.factorial := by
      rw [Fintype.card_equiv (a ⟨p₀,h₀⟩ i),Fintype.card_coe]
    have cb := Fintype.card_equiv (b ⟨p₀,h₀⟩)
    have bound := Fintype.card_le_of_injective f inj
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_pi,ca,cb,hcard] using bound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh,card_empty]; exact Nat.zero_le _
end Blockwise
