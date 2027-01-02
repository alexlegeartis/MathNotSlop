import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Separation.Regular
open Set TopologicalSpace
namespace AVM
def ZD (X : Type*) [TopologicalSpace X] : Prop :=
  IsTopologicalBasis {s : Set X | IsClopen s}
structure Walls (Z : Type*) [TopologicalSpace Z] where
  l : Set Z
  r : Set Z
  cl : IsClosed l
  cr : IsClosed r
  sep : ∀ ⦃x⦄, x ∈ l → x ∉ r
variable {Z : Type*} [TopologicalSpace Z] [NormalSpace Z] [T2Space Z]
lemma grow (p : Walls Z) (Y : Set Z) (hc : IsCompact Y) (hz : ZD Y) :
    ∃ q : Walls Z, p.l ⊆ interior q.l ∧ p.r ⊆ interior q.r ∧
      Y ⊆ interior q.l ∪ interior q.r := by
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hc
  letI : TotallySeparatedSpace Y := totallySeparatedSpace_of_t0_of_basis_clopen hz
  obtain ⟨C,hC,hL,hR⟩ := exists_clopen_of_closed_subset_open
    (p.cl.preimage (continuous_subtype_val : Continuous (Subtype.val : Y → Z)))
    (p.cr.isOpen_compl.preimage continuous_subtype_val) (fun _ hx => p.sep hx)
  let A := p.l ∪ (Subtype.val '' C)
  let B := p.r ∪ (Subtype.val '' Cᶜ)
  have ca : IsClosed A := p.cl.union (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cb : IsClosed B := p.cr.union (hC.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have dis : A ⊆ Bᶜ := by
    rintro x (hx|⟨y,hy,rfl⟩) (hr|⟨z,hz',he⟩)
    · exact p.sep hx hr
    · exact hz' (hL (show z.val ∈ p.l from he.symm ▸ hx))
    · exact hR hy hr
    · exact hz' ((Subtype.ext he : z=y).symm ▸ hy)
  obtain ⟨U,ou,au,ub⟩ := normal_exists_closure_subset ca cb.isOpen_compl dis
  obtain ⟨V,ov,bv,vu⟩ := normal_exists_closure_subset cb isClosed_closure.isOpen_compl
    (show B ⊆ (closure U)ᶜ from fun _ hb hu => ub hu hb)
  have al : A ⊆ interior (closure U) := au.trans (interior_maximal subset_closure ou)
  have br : B ⊆ interior (closure V) := bv.trans (interior_maximal subset_closure ov)
  refine ⟨⟨closure U,closure V,isClosed_closure,isClosed_closure,fun _ a b => vu b a⟩,
    fun _ h => al (.inl h),fun _ h => br (.inl h),?_⟩
  intro x hx
  by_cases h : (⟨x,hx⟩ : Y) ∈ C
  · exact .inl (al (.inr ⟨⟨x,hx⟩,h,rfl⟩))
  · exact .inr (br (.inr ⟨⟨x,hx⟩,h,rfl⟩))
theorem union_zd (Y : ℕ → Set Z) (hc : ∀ i, IsCompact (Y i)) (hz : ∀ i, ZD (Y i))
    (cover : ⋃ i, Y i = Set.univ) : ZD Z := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => IsClopen.isOpen h) ?_
  intro x U hx hu
  let p : Walls Z := ⟨{x},Uᶜ,isClosed_singleton,hu.isClosed_compl,by
    intro y hy; have e : y=x := hy; subst y; exact fun h => h hx⟩
  let w : ℕ → Walls Z := Nat.rec p (fun i a => (grow a (Y i) (hc i) (hz i)).choose)
  have step (i : ℕ) : (w i).l ⊆ interior (w (i+1)).l ∧ (w i).r ⊆ interior (w (i+1)).r ∧
      Y i ⊆ interior (w (i+1)).l ∪ interior (w (i+1)).r :=
    (grow (w i) (Y i) (hc i) (hz i)).choose_spec
  have ml : Monotone (fun i => (w i).l) :=
    monotone_nat_of_le_succ fun i => (step i).1.trans interior_subset
  have mr : Monotone (fun i => (w i).r) :=
    monotone_nat_of_le_succ fun i => (step i).2.1.trans interior_subset
  let L := ⋃ i, interior (w i).l
  let R := ⋃ i, interior (w i).r
  have dis : ∀ ⦃z⦄, z ∈ L → z ∉ R := by
    intro z l r
    obtain ⟨i,hi⟩ := mem_iUnion.mp l
    obtain ⟨j,hj⟩ := mem_iUnion.mp r
    exact (w (max i j)).sep (ml (le_max_left i j) (interior_subset hi))
      (mr (le_max_right i j) (interior_subset hj))
  have eq : Lᶜ = R := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ i, Y i by rw [cover]; trivial)
      rcases (step i).2.2 hi with l|r
      · exact False.elim (h (mem_iUnion.mpr ⟨i+1,l⟩))
      · exact mem_iUnion.mpr ⟨i+1,r⟩
    · exact fun h l => dis l h
  have closed : IsClosed L := isOpen_compl_iff.mp (by rw [eq]; exact isOpen_iUnion fun _ => isOpen_interior)
  refine ⟨L,⟨closed,isOpen_iUnion fun _ => isOpen_interior⟩,
    mem_iUnion.mpr ⟨1,(step 0).1 (show x∈p.l from rfl)⟩,?_⟩
  intro z h
  by_contra nh
  exact dis h (mem_iUnion.mpr ⟨1,(step 0).2.1 (show z∈p.r from nh)⟩)
end AVM
