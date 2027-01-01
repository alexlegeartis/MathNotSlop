module
public import Representation
public import Mathlib.Logic.Equiv.List
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set Finset Filter
namespace DH

theorem ClockRun.infected_needs_seed {G lam seed mark} (R : ClockRun G lam seed mark)
    (c : Bool) {v : G.V} (hv : R.color v=c) : ∃ w,seed w=some c := by
  classical
  let S:=(R.finite_early (R.time v)).toFinset.filter (fun w=>R.color w=c)
  have hvS : v∈S := by simp [S,hv]
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image S R.time ⟨v,hvS⟩
  have hh : R.time w≤R.time v ∧ R.color w=c := by simpa [S] using hw
  cases hs:seed w with
  | none =>
    obtain ⟨e,u,he,hcol,ht⟩ := R.pred_edge w hs
    have hu : R.time u<R.time w := by
      rw [ht]
      exact lt_add_of_pos_right _ (div_pos (R.positive _) (rate_pos R.lam_ge _))
    have huS : u∈S := by simp [S,hu.le.trans hh.1,←hcol,hh.2]
    exact False.elim ((not_lt_of_ge (hmin _ huS)) hu)
  | some d =>
    have hd := (R.seed_time w d hs).2
    exact ⟨w,by rwa [←hd,hh.2] at hs⟩

theorem ClockRun.both_seeds {G lam seed mark} (R : ClockRun G lam seed mark) (h : R.BothInfinite) :
    (∃ w,seed w=some false) ∧ (∃ w,seed w=some true) := by
  obtain ⟨v,hv⟩ := h.1.nonempty
  obtain ⟨w,hw⟩ := h.2.nonempty
  exact ⟨R.infected_needs_seed false hv,R.infected_needs_seed true hw⟩

theorem ClockLaw.positive_needs_seeds {G lam seed} (C : ClockLaw G lam seed)
    (hp : 0<C.μ C.coexEvent) : (∃ w,seed w=some false) ∧ (∃ w,seed w=some true) := by
  have hne : C.coexEvent.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hp
    exact (lt_irrefl _) hp
  obtain ⟨ω,R,hR,hInf⟩ := hne
  exact R.both_seeds hInf

/-- Countable intersections of countable unions of measurable
individual vertex-color events characterize coexistence. -/
theorem ClockLaw.coex_measurable {G lam seed} (C : ClockLaw G lam seed) :
    @MeasurableSet C.Ω C.measurableΩ C.coexEvent := by
  classical
  letI : MeasurableSpace C.Ω := C.measurableΩ
  letI : Countable G.V := G.countV
  let E (v : G.V) (c : Bool) := {ω : C.Ω | ∃ R,C.run ω=some R ∧ R.color v=c}
  let H (c : Bool) := ⋂ S : Finset G.V, ⋃ v : G.V,⋃ (_ : v∉S),E v c
  have hE (v : G.V) (c : Bool) : MeasurableSet (E v c) := C.measurable_color v c
  have hH (c : Bool) : MeasurableSet (H c) :=
    MeasurableSet.iInter fun S=>MeasurableSet.iUnion fun v=>MeasurableSet.iUnion fun _=>hE v c
  have heq : C.coexEvent=H false∩H true := by
    ext ω
    constructor
    · rintro ⟨R,hR,hInf⟩
      constructor
      · apply Set.mem_iInter.mpr
        intro S
        obtain ⟨v,hv,hvs⟩ := hInf.1.exists_notMem_finset S
        exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hvs,R,hR,hv⟩⟩
      · apply Set.mem_iInter.mpr
        intro S
        obtain ⟨v,hv,hvs⟩ := hInf.2.exists_notMem_finset S
        exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hvs,R,hR,hv⟩⟩
    · rintro ⟨hf,ht⟩
      have hh := Set.mem_iInter.mp hf ∅
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hh
      obtain ⟨hv',R,hR,hc⟩ := Set.mem_iUnion.mp hv
      refine ⟨R,hR,?_⟩
      have inf (c : Bool) (hc : ω∈H c) : {v | R.color v=c}.Infinite := by
        intro hfin
        have h := Set.mem_iInter.mp hc hfin.toFinset
        obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
        obtain ⟨hwn,R',hR',hwc⟩ := Set.mem_iUnion.mp hw
        have he : R=R' := Option.some.inj (hR.symm.trans hR')
        subst R'
        exact hwn (hfin.mem_toFinset.mpr hwc)
      exact ⟨inf false hf,inf true ht⟩
  rw [heq]
  exact (hH false).inter (hH true)

/-- The normalized source definition may require finite nonempty
initial sets for both types, not merely nonempty union. They coincide. -/
theorem coex_two_seeds (M : RichardsonConstruction) (G : GraphData) (lam : ℝ) :
    lam∈Coex M G ↔ ∃ (hl : 1≤lam) (seed : G.V→Option Bool)
      (hf : {v | seed v≠none}.Finite) (he : ∃ v,seed v≠none),
      (∃ w,seed w=some false) ∧ (∃ w,seed w=some true) ∧
        0<(M G lam seed hl hf he).μ (M G lam seed hl hf he).coexEvent := by
  constructor
  · rintro ⟨hl,seed,hf,he,hpos⟩
    obtain ⟨h₁,h₂⟩ := (M G lam seed hl hf he).positive_needs_seeds hpos
    exact ⟨hl,seed,hf,he,h₁,h₂,hpos⟩
  · rintro ⟨hl,seed,hf,he,_,_,hp⟩
    exact ⟨hl,seed,hf,he,hp⟩

#print axioms DH.ClockRun.both_seeds
#print axioms DH.ClockLaw.coex_measurable
#print axioms DH.coex_two_seeds
end DH
