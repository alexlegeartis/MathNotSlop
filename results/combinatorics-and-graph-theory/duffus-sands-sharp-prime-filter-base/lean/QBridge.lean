import Lift
noncomputable section
open Finset
open scoped Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]
abbrev Rem (α : Type*) [Fintype α] [PartialOrder α] := ↥(rest α)
def forgetQ (I : Finset (Rem α)) : Finset α := I.image Subtype.val
lemma forget_mem (I : Finset (Rem α)) (x : Rem α) : x.val ∈ forgetQ I ↔ x ∈ I := by
  rw [forgetQ,mem_image]
  exact ⟨fun ⟨y,hy,he⟩ => (show y=x from Subtype.ext he) ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
lemma forget_inj : Function.Injective (forgetQ (α:=α)) := by
  intro I J he
  ext x; rw [← forget_mem,← forget_mem J,he]
lemma forget_image (α : Type*) [Fintype α] [PartialOrder α] :
    (ideals (Rem α)).image forgetQ = qideals α := by
  ext K
  rw [mem_image,mem_qideals]
  constructor
  · rintro ⟨I,hi,rfl⟩
    have hd := mem_ideals.mp hi
    constructor
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact u.property
    · intro x hx y hy hle
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (forget_mem I ⟨y,hy⟩).mpr (hd u hu ⟨y,hy⟩ hle)
  · rintro ⟨hs,hd⟩
    let I := (univ : Finset (Rem α)).filter (fun x => x.val ∈ K)
    have mi (x : Rem α) : x ∈ I ↔ x.val ∈ K := by simp [I]
    refine ⟨I,mem_ideals.mpr ?_,?_⟩
    · intro x hx y hy
      exact (mi y).mpr (hd x.val ((mi x).mp hx) y.val y.property hy)
    · ext x
      constructor
      · intro hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        exact (mi u).mp hu
      · intro hx
        exact (forget_mem I ⟨x,hs hx⟩).mpr ((mi _).mpr hx)
lemma countI_Q (α : Type*) [Fintype α] [PartialOrder α] :
    countI (Rem α) = (qideals α).card := by
  rw [← forget_image,card_image_of_injective _ forget_inj]; rfl
lemma up_Q (b : Rem α) :
    up b = ((qideals α).filter (fun I => b.val ∈ I)).card := by
  have e : ((ideals (Rem α)).filter (fun I => b ∈ I)).image forgetQ =
      (qideals α).filter (fun I => b.val ∈ I) := by
    ext K
    rw [mem_image,mem_filter,← forget_image,mem_image]
    constructor
    · rintro ⟨I,hi,rfl⟩
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact ⟨⟨I,h₁,rfl⟩,(forget_mem I b).mpr h₂⟩
    · rintro ⟨⟨I,hi,rfl⟩,hb⟩
      exact ⟨I,mem_filter.mpr ⟨hi,(forget_mem I b).mp hb⟩,rfl⟩
  rw [← e,card_image_of_injective _ forget_inj]
  unfold up
  apply congrArg Finset.card
  ext I; simp only [Finset.mem_filter]
end DS
