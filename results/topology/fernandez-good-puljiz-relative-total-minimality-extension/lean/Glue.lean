import Divides
import BaseCycle
import OldPeriods
import Histories
import FinalCollapse
open Set Topology TopologicalSpace Function
namespace FGP
universe u
set_option maxHeartbeats 1200000 in
theorem glue_periods {K Y : Type u} [TopologicalSpace K] [TopologicalSpace Y]
    [Nonempty K] [CompactSpace K] [MetrizableSpace K] [TotallyDisconnectedSpace K]
    [Nonempty Y] [CompactSpace Y] [MetrizableSpace Y] [TotallyDisconnectedSpace Y] [PerfectSpace Y]
    (f : K ≃ₜ K) (g : Y ≃ₜ Y) (i : K→Y) (he : Extended (⇑f) (⇑g) i)
    (r : ℕ) [NeZero r] :
    ∃ (Z : Type u) (t : TopologicalSpace Z) (G : @Homeomorph Z Z t t),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ PeriodSet (⇑G) = PeriodSet (⇑f) ∪ {d | 0<d ∧ d∣r} := by
  classical
  have hi := he.1.2.1
  let B : Set (Y × ZMod r) := Prod.fst ⁻¹' range i
  have closed : IsClosed B := he.2.1.preimage continuous_fst
  have thin : interior B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hh : a.1 ∈ interior (range i) :=
      mem_interior.mpr ⟨Prod.fst '' interior B,by
        rintro _ ⟨y,hy,rfl⟩
        exact (show y∈B from interior_subset hy),isOpenMap_fst _ isOpen_interior,⟨a,ha,rfl⟩⟩
    rw [he.2.2] at hh
    exact hh
  let p : B → K := fun b => hi.toHomeomorph.symm ⟨b.val.1,b.property⟩
  have cp : Continuous p := hi.toHomeomorph.symm.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun b : B => b.property))
  have val (b : B) : i (p b) = b.val.1 :=
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨b.val.1,b.property⟩)
  have hp : Surjective p := by
    intro x
    exact ⟨⟨(i x,0),⟨x,rfl⟩⟩,hi.injective (val _)⟩
  let S := (Homeomorph.prodCongr g (Homeomorph.refl (ZMod r))).trans (cycleRot Y r)
  have inv (a : Y × ZMod r) : S a ∈ B ↔ a ∈ B := by
    change g a.1 ∈ range i ↔ a.1 ∈ range i
    exact ⟨fun h => by by_contra hn; exact he.1.2.2.2.2.2.1 hn h,fun h => he.1.2.2.2.1 h⟩
  have hs (b : B) : p ⟨S b,(inv b).mpr b.property⟩ = f (p b) := by
    apply hi.injective
    rw [val,← he.1.2.2.1,val]
    rfl
  letI : PerfectSpace (Y × ZMod r) := perfect_prod_left Y r
  letI : Nonempty (Collapse.Space p) := ⟨Collapse.q p (Classical.choice (inferInstance : Nonempty (Y × ZMod r)))⟩
  letI := Collapse.separated p closed cp
  have hc : Cantor (Collapse.Space p) :=
    ⟨inferInstance,inferInstance,Collapse.metric p closed cp,
      isTopologicalBasis_isClopen,Collapse.perfect p hp thin⟩
  let A := Collapse.F p S inv (⇑f) hs
  have bij : Bijective A :=
    ⟨Collapse.injF p hp S inv (⇑f) hs f.injective,Collapse.surj p S inv (⇑f) hs⟩
  let G := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective A bij)
    (Collapse.cf p S inv (⇑f) hs)
  refine ⟨Collapse.Space p,inferInstance,G,hc,?_⟩
  change PeriodSet A = _
  let j := Collapse.i p hp
  have emb : IsEmbedding j := (Collapse.embedding p hp closed cp).isEmbedding
  have semi : Semiconj j (⇑f) A := fun k => (Collapse.restrict p hp S inv (⇑f) hs k).symm
  let q : ZMod r → Y → Collapse.Space p := fun t y => Collapse.q p (y,t)
  have cq (t : ZMod r) : Continuous (q t) :=
    (Collapse.cq p).comp (continuous_id.prodMk continuous_const)
  have step (t : ZMod r) (y : Y) : A (q t y) = q (t+1) (g y) := rfl
  have cover (z : Collapse.Space p) : ∃ t y, q t y = z := by
    obtain ⟨⟨y,t⟩,e⟩ := Collapse.onto p z
    exact ⟨t,y,e⟩
  have glued (t v : ZMod r) (y : Y) (hy : y ∈ range i) : q t y = q v y := by
    apply (Collapse.inside p ⟨(y,t),hy⟩ ⟨(y,v),hy⟩).mpr
    exact hi.injective ((val ⟨(y,t),hy⟩).trans (val ⟨(y,v),hy⟩).symm)
  have orbit (x : Y) : ∃ u, FullOrbit (⇑g) u ∧ u 0 = x :=
    ⟨hist (⇑g) g.surjective x,hist_full (⇑g) g.surjective x,rfl⟩
  apply Set.Subset.antisymm
  · rintro d ⟨hd,L,ne,c,e⟩
    by_cases h : L ⊆ range j
    · exact Or.inl (e ▸ inner_period emb semi ne c h (by rwa [e]))
    obtain ⟨z,hz,hout⟩ := Set.not_subset.mp h
    obtain ⟨t,y,rfl⟩ := cover z
    have hy : y ∉ range i := fun m => hout ((Collapse.mem p hp (y,t)).mpr m)
    right
    refine ⟨hd,?_⟩
    rw [← e]
    exact outer_dvd q cq step bij.1 he.1.2.2.2.2.2.2 g.surjective cover glued orbit c
      (show 0 < d from hd) (by rw [← e]; exact isPeriodicPt_minimalPeriod _ _) ⟨t,y,hy,hz⟩
  · rintro d (h|⟨hd,dr⟩)
    · exact preserve_periods emb semi h
    refine cycle_divisors (fun t => range (q t)) (fun t => isCompact_range (cq t)) ?_ ?_ hd dr
    · intro t
      ext z
      constructor
      · rintro ⟨_,⟨y,rfl⟩,rfl⟩
        exact ⟨g y,(step t y).symm⟩
      · rintro ⟨y,rfl⟩
        obtain ⟨x,rfl⟩ := g.surjective y
        exact ⟨q t x,⟨x,rfl⟩,step t x⟩
    · intro t
      obtain ⟨y,hy⟩ := he.1.2.2.2.2.1
      refine ⟨q t y,⟨y,rfl⟩,?_⟩
      rintro v ⟨x,e⟩
      exact congrArg Prod.snd (Collapse.single p (x := (y,t)) (y := (x,v)) hy e.symm).symm
end FGP
