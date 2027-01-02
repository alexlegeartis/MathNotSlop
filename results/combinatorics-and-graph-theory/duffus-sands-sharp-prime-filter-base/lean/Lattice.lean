import Base
noncomputable section
open Finset
open scoped Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]
def lowerEquiv (α : Type*) [Fintype α] [PartialOrder α] :
    LowerSet α ≃ ↥(ideals α) where
  toFun s := ⟨univ.filter (fun x => x ∈ s), by
    apply mem_ideals.mpr
    intro x hx y hy
    exact mem_filter.mpr ⟨mem_univ _,s.lower hy (mem_filter.mp hx).2⟩⟩
  invFun I := ⟨(I.val : Set α),by
    intro x y hxy hy
    exact (mem_ideals.mp I.property) x hy y hxy⟩
  left_inv s := by
    apply SetLike.ext
    intro x
    change x ∈ univ.filter (fun u => u ∈ s) ↔ x ∈ s
    simp
  right_inv I := by
    apply Subtype.ext
    ext x
    simp
    rfl
variable {L : Type*} [DistribLattice L] [Fintype L] [OrderBot L] [@DecidablePred L SupIrred]
abbrev JI (L : Type*) [DistribLattice L] := {a : L // SupIrred a}
def latEquiv (L : Type*) [DistribLattice L] [Fintype L] [OrderBot L] [@DecidablePred L SupIrred] :
    L ≃ ↥(ideals (JI L)) :=
  OrderIso.lowerSetSupIrred.toEquiv.trans (lowerEquiv (JI L))
lemma lat_mem (a : JI L) (x : L) : a ∈ (latEquiv L x).val ↔ a.val ≤ x := by
  change a ∈ univ.filter (fun b : JI L => b.val ≤ x) ↔ a.val ≤ x
  simp
lemma lat_count : Fintype.card L = countI (JI L) := by
  rw [Fintype.card_congr (latEquiv L), Fintype.card_coe]; rfl
lemma lat_up (a : JI L) : (univ.filter (fun x : L => a.val ≤ x)).card = up a := by
  unfold up
  apply Finset.card_bij (fun x _ => (latEquiv L x).val)
  · intro x hx
    simp only [Finset.mem_filter]
    exact ⟨(latEquiv L x).property,(lat_mem a x).mpr (mem_filter.mp hx).2⟩
  · intro x _ y _ e
    exact (latEquiv L).injective (Subtype.ext e)
  · intro I hI
    simp only [Finset.mem_filter] at hI
    obtain ⟨hi,ha⟩ := hI
    obtain ⟨x,hx⟩ := (latEquiv L).surjective ⟨I,hi⟩
    have e : (latEquiv L x).val = I := congrArg Subtype.val hx
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(lat_mem a x).mp (by rwa [e])⟩,e⟩
end DS
