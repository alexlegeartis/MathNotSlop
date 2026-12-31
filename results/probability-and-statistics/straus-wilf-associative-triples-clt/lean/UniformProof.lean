import Cylinder
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

/-- Uniform sampled maps: independent assignment counts are proved
directly by restriction to the complement of the prescribed cells. -/
theorem uniform_cylinder : UniformCylinderLaw := by
  intro I A _ _ _ _ _ S v
  classical
  let G:Finset (I→A):=univ.filter (fun f=>∀ i∈S,f i=v i)
  let T:Finset I:=univ\S
  have he (f:↥G) : ∀ i∈S,f.val i=v i := (mem_filter.mp f.property).2
  let e : ↥G ≃ (↥T→A) := {
    toFun:=fun f i=>f.val i.val,
    invFun:=fun g=>⟨fun i=>if hi:i∈S then v i else g ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi=>dif_pos hi⟩⟩,
    left_inv:=by
      intro f
      apply Subtype.ext
      funext i
      by_cases hi:i∈S
      · simp [hi,he f i hi]
      · simp [hi],
    right_inv:=by
      intro g
      funext i
      have hi:i.val∉S:=(mem_sdiff.mp i.property).2
      simp [hi]
  }
  have hcount:=Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe] at hcount
  have hT : T.card=Fintype.card I-S.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ S),card_univ]
  rw [hT] at hcount
  have hs:S.card≤Fintype.card I:=by simpa using card_le_card (subset_univ S)
  have hc : (Fintype.card A:ℝ)≠0:=by positivity
  unfold expect
  have hsum : (∑ f:I→A,if ∀ i∈S,f i=v i then (1:ℝ) else 0)=(G.card:ℝ):=by
    simp [G,sum_filter]
  rw [hsum,hcount,Fintype.card_fun]
  push_cast
  let a:ℝ:=Fintype.card A
  change a^(Fintype.card I-S.card)/a^Fintype.card I=(1/a)^S.card
  rw [show a^Fintype.card I=a^(Fintype.card I-S.card)*a^S.card by rw [←pow_add]; congr 1 <;> omega,div_pow,one_pow]
  have ha:a≠0:=hc
  rw [div_mul_cancel_left₀ (pow_ne_zero _ ha),one_div]

#print axioms uniform_cylinder
end StrausWilf
