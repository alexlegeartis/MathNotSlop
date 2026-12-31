import Polyhedra
open scoped Topology
open Set Metric Filter Function TopologicalSpace
namespace KOU
noncomputable section
universe u
variable {A : Type u} [MetricSpace A] [CompactSpace A] [Nonempty A]

/-- Clopen cells from a finite cover, encoded by the membership pattern. Choosing
    one representative per nonempty cell gives a small continuous idempotent
    map with finite range. No connected components or finite-cover theorem is assumed. -/
theorem finite_clopen_retraction (hZ : ZeroDim A) {ε : ℝ} (hε : 0<ε) :
    ∃ p : C(A,A), (range p).Finite ∧ (∀ x, p (p x)=p x) ∧ ∀ x, dist (p x) x<ε := by
  classical
  have H (x : A) := hZ.mem_nhds_iff.mp (ball_mem_nhds x (show 0<ε/2 by linarith))
  choose U hU hxU hsubU using H
  have hCover : (univ : Set A) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hxU x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hU x).2) hCover
  let I := {x : A // x∈s}
  letI : Fintype I := inferInstance
  let pattern (x : A) : Finset I := Finset.univ.filter (fun i => x∈U i.val)
  have heq (x y : A) : pattern x=pattern y ↔ ∀ i:I, x∈U i.val ↔ y∈U i.val := by
    constructor
    · intro h i
      have hh := congrArg (fun t : Finset I => i∈t) h
      simpa [pattern] using hh
    · intro h
      ext i
      simpa [pattern] using h i
  let rep (b : Finset I) : A := if h : ∃ x, pattern x=b then Classical.choose h else Classical.choice ‹Nonempty A›
  have hrep (x : A) : pattern (rep (pattern x))=pattern x := by
    have H : ∃ y, pattern y=pattern x := ⟨x,rfl⟩
    simp only [rep,dif_pos H]
    exact Classical.choose_spec H
  let p (x : A) := rep (pattern x)
  have hpatt (x : A) : pattern (p x)=pattern x := hrep x
  have hId (x : A) : p (p x)=p x := by simp [p,hrep]
  have hcell (x : A) : IsClopen {y : A | pattern y=pattern x} := by
    let V (i : I) := if x∈U i.val then U i.val else (U i.val)ᶜ
    have he : {y : A | pattern y=pattern x} = ⋂ i, V i := by
      ext y
      simp only [mem_setOf_eq,heq,mem_iInter]
      constructor
      · intro h i
        by_cases hx : x∈U i.val <;> simp [V,hx,h i]
      · intro h i
        by_cases hx : x∈U i.val
        · have hh := h i
          simp [V,hx] at hh
          simp [hx,hh]
        · have hh := h i
          simp [V,hx] at hh
          simp [hx,hh]
    rw [he]
    apply isClopen_iInter_of_finite
    intro i
    by_cases h : x∈U i.val
    · exact (by simpa [V,h] using hU i.val)
    · exact (by simpa [V,h] using (hU i.val).compl)
  have hpCont : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hnhds := (hcell x).2.mem_nhds (show x∈{y : A | pattern y=pattern x} from rfl)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hnhds] with y hy
    change p y=p x
    change pattern y=pattern x at hy
    simp [p,hy]
  have hrange : (range p).Finite := (Set.finite_range rep).subset (by
    rintro y ⟨x,rfl⟩
    exact ⟨pattern x,rfl⟩)
  refine ⟨⟨p,hpCont⟩,hrange,hId,?_⟩
  intro x
  obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  let i : I := ⟨a,ha⟩
  have hpU : p x∈U a := ((heq (p x) x).mp (hpatt x) i).mpr hax
  have h1 : dist (p x) a<ε/2 := hsubU a hpU
  have h2 : dist x a<ε/2 := hsubU a hax
  change dist (p x) x<ε
  linarith [dist_triangle_left (p x) x a,dist_comm a (p x),dist_comm a x]
end
end KOU
