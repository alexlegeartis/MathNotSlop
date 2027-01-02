import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Metrizable.Urysohn
import Collapse
import Base
import Mathlib.Topology.Metrizable.Urysohn
open Set Topology TopologicalSpace
namespace FGP.Collapse
noncomputable section
variable {Y K : Type*} [TopologicalSpace Y] [TopologicalSpace K]
  {B : Set Y} (p : B → K) (hp : Function.Surjective p)
lemma descend {C : Set Y} (hc : IsClopen C)
    (sat : ∀ x y, q p x = q p y → x∈C → y∈C) :
    IsClopen (q p '' C) ∧ ∀ y, q p y ∈ q p '' C ↔ y∈C := by
  have e : q p ⁻¹' (q p '' C) = C := by
    ext y
    exact ⟨fun ⟨x,hx,h⟩ => sat x y h hx,fun hy => ⟨y,hy,rfl⟩⟩
  refine ⟨⟨(quotient p).isCoinducing.isClosed_preimage.mp ?_,
    (quotient p).isCoinducing.isOpen_preimage.mp ?_⟩,?_⟩
  · rw [e]; exact hc.isClosed
  · rw [e]; exact hc.isOpen
  · intro y; exact Set.ext_iff.mp e y
variable [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
  [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
lemma apart (hb : IsClosed B) {x y : Y} (hx : x∉B) (hne : q p x ≠ q p y) :
    ∃ D : Set (Space p), IsClopen D ∧ q p x∈D ∧ q p y∉D := by
  have hxy : x≠y := fun e => hne (congrArg (q p) e)
  obtain ⟨C,hc,h1,h2⟩ := exists_clopen_of_closed_subset_open
    (isClosed_singleton (x:=x)) (hb.union (isClosed_singleton (x:=y))).isOpen_compl
    (singleton_subset_iff.mpr (show x ∉ B ∪ {y} from fun h => h.elim hx hxy))
  have hsat : ∀ u v, q p u=q p v → u∈C → v∈C := by
    intro u v e hu
    exact (single p (fun h => h2 hu (.inl h)) e) ▸ hu
  obtain ⟨hd,he⟩ := descend p hc hsat
  exact ⟨_,hd,(he x).mpr (h1 rfl),fun h => h2 ((he y).mp h) (.inr rfl)⟩
lemma separated (hb : IsClosed B) (cp : Continuous p) : TotallySeparatedSpace (Space p) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro a b h
  obtain ⟨x,rfl⟩ := onto p a
  obtain ⟨y,rfl⟩ := onto p b
  by_cases hx : x∈B
  · by_cases hy : y∈B
    · letI : CompactSpace B := isCompact_iff_compactSpace.mp hb.isCompact
      have hn : p ⟨x,hx⟩ ≠ p ⟨y,hy⟩ := fun e => h ((inside p _ _).mpr e)
      obtain ⟨T,ht,tx,ty⟩ := exists_isClopen_of_totally_separated hn
      let A := (Subtype.val : B → Y) '' (p ⁻¹' T)
      let D := (Subtype.val : B → Y) '' (p ⁻¹' Tᶜ)
      have ca : IsClosed A := ((ht.isClosed.preimage cp).isCompact.image continuous_subtype_val).isClosed
      have cd : IsClosed D := ((ht.isOpen.isClosed_compl.preimage cp).isCompact.image continuous_subtype_val).isClosed
      have dis : A ⊆ Dᶜ := by
        rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
        exact hv ((Subtype.ext e : v=u).symm ▸ hu)
      obtain ⟨C,hc,h1,h2⟩ := exists_clopen_of_closed_subset_open ca cd.isOpen_compl dis
      have iffC (u : B) : u.val∈C ↔ p u∈T :=
        ⟨fun m => by by_contra no; exact h2 m ⟨u,no,rfl⟩,fun m => h1 ⟨u,m,rfl⟩⟩
      have sat : ∀ u v, q p u=q p v → u∈C → v∈C := by
        intro u v e m
        by_cases hu : u∈B
        · by_cases hv : v∈B
          · exact (iffC ⟨v,hv⟩).mpr (((inside p ⟨u,hu⟩ ⟨v,hv⟩).mp e) ▸ (iffC ⟨u,hu⟩).mp m)
          · exact (single p hv e.symm).symm ▸ m
        · exact single p hu e ▸ m
      obtain ⟨hd,he⟩ := descend p hc sat
      exact ⟨_,hd,(he x).mpr ((iffC ⟨x,hx⟩).mpr tx),
        fun m => ty ((iffC ⟨y,hy⟩).mp ((he y).mp m))⟩
    · obtain ⟨D,hd,dy,dx⟩ := apart p hb hy h.symm
      exact ⟨Dᶜ,hd.compl,dx,fun n => n dy⟩
  · exact apart p hb hx h
lemma embedding (hb : IsClosed B) (cp : Continuous p) : IsClosedEmbedding (i p hp) := by
  letI := separated p hb cp
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hb.isCompact
  apply Continuous.isClosedEmbedding _ (inj p hp)
  apply (IsQuotientMap.of_surjective_continuous hp cp).continuous_iff.mpr
  rw [show i p hp ∘ p = q p ∘ Subtype.val by funext b; exact ib p hp b]
  exact (cq p).comp continuous_subtype_val
lemma metric [MetrizableSpace Y] (hb : IsClosed B) (cp : Continuous p) :
    MetrizableSpace (Space p) := by
  letI := separated p hb cp
  letI : Countable (Clopens Y) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let pull : Clopens (Space p) → Clopens Y := fun s => ⟨q p ⁻¹' (s : Set _),s.isClopen.preimage (cq p)⟩
  have hi : Function.Injective pull := by
    intro s t he
    apply SetLike.coe_injective
    exact (onto p).preimage_injective (congrArg (fun c : Clopens Y => (c : Set Y)) he)
  letI : Countable (Clopens (Space p)) := hi.countable
  letI : SecondCountableTopology (Space p) := Clopens.countable_iff_secondCountable.mp inferInstance
  infer_instance
end
end FGP.Collapse
