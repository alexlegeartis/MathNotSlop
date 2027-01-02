import Separation
import Transfer
open Set Topology TopologicalSpace
namespace FGP.Collapse
noncomputable section
variable {Y K : Type*} [TopologicalSpace Y] [TopologicalSpace K]
  {B : Set Y} (p : B → K) (hp : Function.Surjective p)
  (S : Y ≃ₜ Y) (hB : ∀ y, S y ∈ B ↔ y ∈ B) (f : K → K)
  (hs : ∀ b : B, p ⟨S b,(hB b).mpr b.property⟩ = f (p b))
lemma complement (hb : IsClosed B) : ComplementHomeo (F p S hB f hs) (i p hp) := by
  let g : ↥(Bᶜ : Set Y) → Space p := fun x => q p x
  have hg : ∀ x, g x ∈ (range (i p hp))ᶜ := fun x h => x.property ((mem p hp _).mp h)
  let r := ((range (i p hp))ᶜ).codRestrict g hg
  have op : IsOpenMap g := by
    intro U hU
    apply (quotient p).isCoinducing.isOpen_preimage.mp
    have eqn : q p ⁻¹' (g '' U) = Subtype.val '' U := by
      ext y
      constructor
      · rintro ⟨x,hx,e⟩
        exact ⟨x,hx,single p x.property e⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
    rw [eqn]
    exact hb.isOpen_compl.isOpenMap_subtype_val U hU
  have bij : Function.Bijective r := by
    constructor
    · intro x y h
      exact Subtype.ext (single p x.property (congrArg Subtype.val h))
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := onto p z
      exact ⟨⟨x,fun hx => hz ((mem p hp x).mpr hx)⟩,rfl⟩
  let e := (Equiv.ofBijective r bij).toHomeomorphOfContinuousOpen
    (((cq p).comp continuous_subtype_val).subtype_mk hg) (op.codRestrict hg)
  let t : ↥(Bᶜ : Set Y) ≃ₜ ↥(Bᶜ : Set Y) := {
    toFun := fun x => ⟨S x,fun h => x.property ((hB x).mp h)⟩
    invFun := fun x => ⟨S.symm x,fun h => x.property (by simpa using (hB _).mpr h)⟩
    left_inv := fun x => Subtype.ext (S.symm_apply_apply x)
    right_inv := fun x => Subtype.ext (S.apply_symm_apply x)
    continuous_toFun := (S.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (S.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨(e.symm.trans t).trans e,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  change (e (t (e.symm (e x)))).val = _
  rw [e.symm_apply_apply]
  rfl
lemma strong (hb : IsClosed B) : Strong (F p S hB f hs) (i p hp) := by
  have h := surj p S hB f hs
  refine ⟨h,?_,?_,complement p hp S hB f hs hb⟩
  · ext z
    obtain ⟨x,rfl⟩ := h z
    constructor
    · rintro ⟨y,hy,rfl'⟩
      rw [← rfl']
      exact (invmem p hp S hB f hs y).mpr hy
    · exact fun hx => ⟨x,(invmem p hp S hB f hs x).mp hx,rfl⟩
  · ext z
    obtain ⟨x,rfl⟩ := h z
    constructor
    · rintro ⟨y,hy,e⟩
      rw [← e]
      exact fun m => hy ((invmem p hp S hB f hs y).mp m)
    · exact fun hx => ⟨x,fun m => hx ((invmem p hp S hB f hs x).mpr m),rfl⟩
variable [Nonempty Y] [CompactSpace Y] [MetrizableSpace Y] [TotallyDisconnectedSpace Y]
  [PerfectSpace Y] [CompactSpace K] [MetrizableSpace K] [TotallyDisconnectedSpace K]
lemma result (hb : IsClosed B) (hn : interior B = ∅) (cp : Continuous p) (hd : DensePowers B S) :
    Cantor (Space p) ∧ Extended f (F p S hB f hs) (i p hp) ∧ Strong (F p S hB f hs) (i p hp) := by
  letI := separated p hb cp
  letI : Nonempty (Space p) := ⟨q p (Classical.choice ‹Nonempty Y›)⟩
  have emb := embedding p hp hb cp
  have hthin := thin p hp hn
  have ne : (range (i p hp))ᶜ.Nonempty := (interior_eq_empty_iff_dense_compl.mp hthin).nonempty
  refine ⟨⟨inferInstance,inferInstance,metric p hb cp,loc_compact_Haus_tot_disc_of_zero_dim,
    perfect p hp hn⟩,⟨⟨cf p S hB f hs,emb.isEmbedding,restrict p hp S hB f hs,
    ?_,ne,?_,powers p hp S hB f hs hd⟩,emb.isClosed_range,hthin⟩,strong p hp S hB f hs hb⟩
  · exact fun z hz => (invmem p hp S hB f hs z).mpr hz
  · exact fun z hz h => hz ((invmem p hp S hB f hs z).mp h)
end
end FGP.Collapse
