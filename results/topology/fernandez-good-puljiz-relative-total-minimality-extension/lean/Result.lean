import Powers
import FinalCollapse
import Vacuous
import Necessary
import OrbitClosure
open Set TopologicalSpace Topology Function
namespace FGP
noncomputable section
universe u
variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K]
    [TotallyDisconnectedSpace K] [Nonempty K]
/-- Nonvacuous extension for every surjective continuous map on a nonempty compact metrizable
zero-dimensional space. The topology of the output space is part of the existential witness. -/
theorem onto_extension {f : K→K} (hf : Continuous f) (hs : Function.Surjective f) :
    ∃ (Z : Type u) (t : TopologicalSpace Z) (F : Z→Z) (i : K→Z),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ Extended f F i ∧ Strong F i ∧ ExternalOrbit (range i) F ∧
      (∀ z∉range i, ∃! v : ℤ→Z, FullOrbit F v ∧ v 0=z) ∧
      (Function.Injective f → ∃ H : Z ≃ₜ Z, ⇑H=F) := by
  let d : ℕ→K := denseSeq K
  have hd : DenseRange d := denseRange_denseSeq K
  letI : Nonempty (Y f d) := Y_nonempty f d
  letI : CompactSpace (Y f d) := Y_compact f d
  letI : MetrizableSpace (Y f d) := Y_metrizable f d
  letI : PerfectSpace (Y f d) := Y_perfect f d
  letI : TotallySeparatedSpace (Y f d) := totallySeparatedSpace_of_t0_of_basis_clopen (Y_zd f d)
  let p := coord f d
  have hp : Function.Surjective p := coord_surj f d hf hd hs
  let S := sys f d
  have hB := B_preserve f d
  have hc := coord_comm f d hf
  let F := Collapse.F p S hB f hc
  let i := Collapse.i p hp
  obtain ⟨hC,hE,hS⟩ := Collapse.result p hp S hB f hc (B_closed f d) (B_thin f d) (coord_cont f d) (dense_powers f d)
  haveI : CompactSpace (Collapse.Space p) := hC.2.1
  haveI : MetrizableSpace (Collapse.Space p) := hC.2.2.1
  have hU (z : Collapse.Space p) (hz : z∉range i) : ∃! v : ℤ→Collapse.Space p, FullOrbit F v ∧ v 0=z :=
    unique_external hE.1 hS z hz
  obtain ⟨z,hz⟩ := hE.1.2.2.2.2.1
  obtain ⟨v,hv,_⟩ := hU z hz
  refine ⟨Collapse.Space p,inferInstance,F,i,hC,hE,hS,⟨v,hv.1,by rw [hv.2]; exact hz⟩,hU,?_⟩
  exact fun hinj=>homeo_extension hE.1 hS hinj
/-- The nonvacuous homeomorphism case used in the hyperspace gluing. -/
theorem extend_homeo (f : K ≃ₜ K) :
    ∃ (Z : Type u) (t : TopologicalSpace Z) (g : @Homeomorph Z Z t t) (i : K→Z),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ Extended (⇑f) (⇑g) i := by
  obtain ⟨Z,t,F,i,hC,hE,hS,hO,hU,hH⟩ := onto_extension f.continuous f.surjective
  haveI : TopologicalSpace Z := t
  obtain ⟨g,hg⟩ := hH f.injective
  exact ⟨Z,t,g,i,hC,by rwa [hg]⟩
lemma pad_cantor : Cantor (K × Bits264) :=
  ⟨inferInstance,inferInstance,inferInstance,isTopologicalBasis_isClopen,pad_perfect K⟩
/-- Full literal existence including nonsurjective maps, with nowhere dense embedded copy. -/
theorem extension {f : K→K} (hf : Continuous f) :
    ∃ (Z : Type u) (t : TopologicalSpace Z) (F : Z→Z) (i : K→Z),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ Extended f F i := by
  by_cases hs : Function.Surjective f
  · obtain ⟨Z,t,F,i,hC,hE,_⟩ := onto_extension hf hs
    exact ⟨Z,t,F,i,hC,hE⟩
  · exact ⟨K × Bits264,inferInstance,pad f,zeroEmb,pad_cantor,pad_extended hf⟩
/-- In *every* literal extension to a compact Hausdorff space, an external full orbit forces onto dynamics. -/
theorem no_external_of_nonsurj {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {f : K→K} {F : Z→Z} {i : K→Z} (hn : ¬ Function.Surjective f) (he : Literal f F i) :
    ¬ ExternalOrbit (range i) F := fun h=>hn (onto_of_external he h)
theorem extension_external_iff {f : K→K} (hf : Continuous f) :
    (∃ (Z : Type u) (t : TopologicalSpace Z) (F : Z→Z) (i : K→Z),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ Extended f F i ∧ ExternalOrbit (range i) F) ↔ Function.Surjective f := by
  constructor
  · rintro ⟨Z,t,F,i,hC,hE,hO⟩
    letI : TopologicalSpace Z := t
    haveI : CompactSpace Z := hC.2.1
    haveI : MetrizableSpace Z := hC.2.2.1
    exact onto_of_external hE.1 hO
  · intro hs
    obtain ⟨Z,t,F,i,hC,hE,_,hO,_⟩ := onto_extension hf hs
    exact ⟨Z,t,F,i,hC,hE,hO⟩
end
end FGP
namespace FGP
lemma zd_iff_disconnected {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ZD X ↔ TotallyDisconnectedSpace X := by
  constructor
  · intro h
    letI : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen h
    infer_instance
  · intro h
    letI : TotallyDisconnectedSpace X := h
    exact isTopologicalBasis_isClopen
end FGP
