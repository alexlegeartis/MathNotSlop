import Block
import Mix
import Orbit
import EdgeCount
namespace Katona
open Set MeasureTheory
noncomputable section
open Classical
variable (r : ℕ → ℕ) (K : ℕ → Set Ω)
abbrev X := ↥(space K)
def tip : X K := ⟨0,Or.inl rfl⟩
def edges : Set (X K × X K) :=
  (fun z : X K × X K => (z.1.val,z.2.val)) ⁻¹' rel (fun j => localRel (r j) (K j))
theorem edge_tip : (tip K,tip K) ∈ edges r K := Or.inl rfl
theorem edge_lift j x y (h : (x,y) ∈ localRel (r j) (K j)) :
    (lift K j x,lift K j y) ∈ edges r K := by
  change ( (lift K j x).val,(lift K j y).val) ∈ rel _
  rw [lift_val K h.1,lift_val K h.2.1]
  exact Or.inr (mem_iUnion.mpr ⟨j,(x,y),h,rfl⟩)
theorem edge_cases {z w : X K} (h : (z,w) ∈ edges r K) :
    (z = tip K ∧ w = tip K) ∨ ∃ j x y, (x,y) ∈ localRel (r j) (K j) ∧
      z = lift K j x ∧ w = lift K j y := by
  rcases h with h | h
  · have H := Prod.mk.inj h
    exact Or.inl ⟨Subtype.ext H.1,Subtype.ext H.2⟩
  · obtain ⟨j,⟨x,y⟩,h,he⟩ := mem_iUnion.mp h
    have H := Prod.mk.inj he
    exact Or.inr ⟨j,x,y,h,Subtype.ext ((H.1).symm.trans (lift_val K h.1).symm),
      Subtype.ext ((H.2).symm.trans (lift_val K h.2.1).symm)⟩
theorem edge_compact (hk : ∀ j, IsCompact (K j)) : IsCompact (edges r K) := by
  letI : CompactSpace (X K) := isCompact_iff_compactSpace.mp (space_compact K hk)
  exact ((rel_compact _ (fun j => local_compact _ _ (hk j))).isClosed.preimage
    (continuous_subtype_val.comp continuous_fst |>.prodMk (continuous_subtype_val.comp continuous_snd))).isCompact
theorem edge_symm {z w : X K} (h : (z,w) ∈ edges r K) : (w,z) ∈ edges r K := by
  rcases edge_cases r K h with ⟨rfl,rfl⟩ | ⟨j,x,y,hl,rfl,rfl⟩
  · exact edge_tip r K
  · exact edge_lift r K j _ _ (local_symm _ _ hl)
theorem lift_unique {i j : ℕ} {x y : Ω} (hx : x ∈ K i) (hy : y ∈ K j)
    (h : lift K i x = lift K j y) : i=j ∧ x=y := by
  have H := congrArg Subtype.val h
  rw [lift_val K hx,lift_val K hy] at H
  have hij := tag_eq H
  subst j
  exact ⟨rfl,emb_inj _ H⟩
theorem lift_ne_tip {j x} (hx : x ∈ K j) : lift K j x ≠ tip K := by
  intro h
  have H := congrArg (fun z : X K => z.val.1) h
  rw [show (lift K j x).val.1 = (emb j x).1 by rw [lift_val K hx]] at H
  exact (tag_pos j x).ne' H
def hasRep (z : X K) := ∃ i : ℕ, ∃ x ∈ K i, z = lift K i x
def parent (z : X K) : X K :=
  if h : hasRep K z then lift K h.choose (orbitParent (r h.choose) h.choose_spec.choose)
  else tip K
theorem parent_val j x (hx : x ∈ K j) :
    parent r K (lift K j x) = lift K j (orbitParent (r j) x) := by
  have h : hasRep K (lift K j x) := ⟨j,x,hx,rfl⟩
  rw [parent,dif_pos h]
  obtain ⟨hi,hx'⟩ := lift_unique K hx h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
  have E : (h.choose,h.choose_spec.choose) = (j,x) := Prod.ext hi.symm hx'.symm
  exact congrArg (fun z : ℕ×Ω => lift K z.1 (orbitParent (r z.1) z.2)) E
theorem parent_tip : parent r K (tip K) = tip K := by
  rw [parent,dif_neg]
  rintro ⟨j,x,hx,h⟩
  exact lift_ne_tip K hx h.symm
theorem all_edge_count (hf : ∀ j, K j ⊆ free (r j)) (Y : Finset (X K)) :
    ((Y ×ˢ Y).filter (fun z => z ∈ edges r K)).card ≤ 2*Y.card := by
  apply count_directed (fun z w => (z,w) ∈ edges r K) Y (parent r K)
  intro z hz w hw H
  rcases edge_cases r K H with ⟨rfl,rfl⟩ | ⟨j,x,y,⟨hx,hy,s,hs⟩,rfl,rfl⟩
  · exact Or.inl (parent_tip r K)
  · change shift (r j) (gen (r j) s) x = y at hs
    rw [parent_val r K j x hx,parent_val r K j y hy,← hs]
    rcases orbit_step _ x (hf j hx) s with H|H
    · exact Or.inr (congrArg (lift K j) H)
    · exact Or.inl (congrArg (lift K j) H)
end
end Katona
