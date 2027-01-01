import CubeBasics
import Mathlib.Data.Fintype.Powerset
open Finset
noncomputable section
namespace Readdy
variable {r n : ℕ}
def decodeMask (s : Finset (Fin n)) (c : {j // j ∉ s} → Fin r) : String r n :=
  fun j => if h : j ∈ s then Symbol.star else Symbol.color (c ⟨j,h⟩)

lemma mask_stars (s : Finset (Fin n)) (c : {j // j ∉ s} → Fin r) :
    stars (decodeMask s c) = s := by
  ext j
  rw [mem_stars]
  by_cases h : j ∈ s <;> simp [decodeMask,h]

lemma mask_count (s : Finset (Fin n)) :
    Fintype.card {f : String r n // stars f = s} = r^(n-s.card) := by
  classical
  let D : ({j // j ∉ s} → Fin r) → {f : String r n // stars f = s} :=
    fun c => ⟨decodeMask s c, mask_stars s c⟩
  have hb : Function.Bijective D := by
    constructor
    · intro a b h
      funext j
      have hh := congrFun (congrArg Subtype.val h) j.val
      simpa [D,decodeMask,j.property] using hh
    · rintro ⟨f,hf⟩
      have h : ∀ j : {j // j ∉ s}, ∃ c : Fin r, f j.val = Symbol.color c := by
        intro j
        cases e : f j.val with
        | color c => exact ⟨c,rfl⟩
        | star =>
          have hj : j.val ∈ stars f := (mem_stars f _).mpr e
          have hj' : j.val ∈ s := Eq.mp (congrArg (fun t : Finset (Fin n) => j.val ∈ t) hf) hj
          exact False.elim (j.property hj')
      choose c hc using h
      refine ⟨c,Subtype.ext ?_⟩
      funext j
      change decodeMask s c j = f j
      by_cases hj : j ∈ s
      · have hh : f j = Symbol.star := (mem_stars f j).mp (by rwa [hf])
        simp [decodeMask,hj,hh]
      · simpa [decodeMask,hj] using (hc ⟨j,hj⟩).symm
  rw [← Fintype.card_congr (Equiv.ofBijective D hb), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl (fun j => j ∈ s)]
  simp

lemma rank_count_mask (r n i : ℕ) :
    Fintype.card {f : String r n // starCount f = i} = n.choose i * r^(n-i) := by
  classical
  let F : {f : String r n // starCount f = i} → {s : Finset (Fin n) // s.card = i} :=
    fun f => ⟨stars f.val, f.property⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv F), Fintype.card_sigma]
  have h : ∀ s, Fintype.card {f // F f = s} = r^(n-i) := by
    intro s
    let e : {f // F f = s} ≃ {g : String r n // stars g = s.val} :=
      { toFun := fun f => ⟨f.val.val, congrArg Subtype.val f.property⟩
        invFun := fun g => ⟨⟨g.val, by unfold starCount; rw [g.property,s.property]⟩,
          Subtype.ext g.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,mask_count,s.property]
  simp [h]
end Readdy
