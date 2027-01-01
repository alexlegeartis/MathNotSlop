import LocalGlobal

open MeasureTheory Set Filter
open scoped Topology
namespace Steinwart
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Passing from compact local brackets to the entire open level interval
    preserves the exact Borel map, including arbitrary weak-star Borel sets. -/
theorem measurable_local_brackets {Y : Type*} [MeasurableSpace Y]
    (F : ℝ → Y) (J : Set ℝ)
    (hlocal : ∀ r ∈ J, ∃ a b : ℝ, a < r ∧ r < b ∧ Icc a b ⊆ J ∧
      Measurable (fun s : Icc a b => F s)) :
    Measurable (fun r : J => F r) := by
  choose a b ha hb hsub hm using hlocal
  let U : J → Set ℝ := fun r => Ioo (a r r.property) (b r r.property)
  have hc : J ⊆ ⋃ j : J, U j := by
    intro r hr
    exact mem_iUnion.2 ⟨⟨r,hr⟩,⟨ha r hr,hb r hr⟩⟩
  obtain ⟨S,hS,hcov⟩ := (HereditarilyLindelofSpace.isLindelof J).elim_countable_subcover U
    (fun _ => isOpen_Ioo) hc
  intro T hT
  have hmeas (j : J) : MeasurableSet (F ⁻¹' T ∩ U j) := by
    have hl := (hm j j.property) hT
    have hi := (MeasurableEmbedding.subtype_coe
      (measurableSet_Icc : MeasurableSet (Icc (a j j.property) (b j j.property)))).measurableSet_image' hl
    have heq : ((↑) '' ((fun s : Icc (a j j.property) (b j j.property) => F s) ⁻¹' T)) =
        F ⁻¹' T ∩ Icc (a j j.property) (b j j.property) := by
      ext r
      simp [and_comm]
    rw [heq] at hi
    have heq' : (F ⁻¹' T ∩ Icc (a j j.property) (b j j.property)) ∩ U j = F ⁻¹' T ∩ U j := by
      ext r; constructor
      · rintro ⟨⟨hr,_⟩,hu⟩; exact ⟨hr,hu⟩
      · rintro ⟨hr,hu⟩; exact ⟨⟨hr,⟨hu.1.le,hu.2.le⟩⟩,hu⟩
    rw [← heq']
    exact hi.inter measurableSet_Ioo
  have heq : F ⁻¹' T ∩ J = ⋃ j ∈ S, F ⁻¹' T ∩ U j := by
    ext r
    constructor
    · rintro ⟨hr,hrJ⟩
      obtain ⟨j,hj⟩ := mem_iUnion.1 (hcov hrJ)
      obtain ⟨hjS,hjr⟩ := mem_iUnion.1 hj
      exact mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hjS,hr,hjr⟩⟩
    · intro hr
      obtain ⟨j,hj⟩ := mem_iUnion.1 hr
      obtain ⟨hjS,hrt,hru⟩ := mem_iUnion.1 hj
      exact ⟨hrt,(hsub j j.property) ⟨hru.1.le,hru.2.le⟩⟩
  have hglob : MeasurableSet (F ⁻¹' T ∩ J) := heq ▸
    MeasurableSet.biUnion hS (fun j _ => hmeas j)
  have hp := hglob.preimage (measurable_subtype_coe : Measurable ((↑) : J → ℝ))
  convert hp using 1
  ext r
  simp [r.property]

namespace Family
variable (D : Family E)

theorem K_norm_lower (m : E) (hm : m ∈ D.B) (hlo : ∀ r ∈ D.J, D.G m < r)
    (r : ℝ) (hr : r ∈ D.J) : 1 ≤ ‖D.K m r‖ * ‖m‖ := by
  simpa [D.K_anchor m hm hlo r hr] using (D.K m r).le_opNorm m

theorem global_weak_borel (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E)) :
    Measurable (fun r : D.J => (⟨D.Z r⟩ : WeakStar E)) := by
  apply measurable_local_brackets (fun r => (⟨D.Z r⟩ : WeakStar E))
  intro r hr
  obtain ⟨a,b,ha,hb,hsub,m,hm,p,hp,hma,hbp,hc⟩ := D.anchor_local hI C hC hcone hdense r hr
  let D' := D.restrict (Icc a b) hsub
  exact ⟨a,b,ha,hb,hsub,D'.Z_borel_weak m hm (fun s hs => hma.trans_le hs.1) hc⟩

local instance : MeasurableSpace (E →L[ℝ] ℝ) := borel _
local instance : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩

theorem global_norm_borel [TopologicalSpace.SeparableSpace (E →L[ℝ] ℝ)]
    (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E)) :
    Measurable (fun r : D.J => D.Z r) := by
  apply measurable_local_brackets D.Z
  intro r hr
  obtain ⟨a,b,ha,hb,hsub,m,hm,p,hp,hma,hbp,hc⟩ := D.anchor_local hI C hC hcone hdense r hr
  let D' := D.restrict (Icc a b) hsub
  exact ⟨a,b,ha,hb,hsub,D'.Z_borel_norm m hm (fun s hs => hma.trans_le hs.1) hc⟩

theorem global_G5_iff (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (hspan : D.LevelSpan) (hquot : UnitKernelDistance E) :
    D.AllG5 ↔ ∀ x : E, ContinuousOn (fun r => D.Z r x) D.J := by
  constructor
  · intro hG x r hr
    obtain ⟨a,b,ha,hb,hsub,m,hm,p,hp,hma,hbp,hc⟩ := D.anchor_local hI C hC hcone hdense r hr
    let D' := D.restrict (Icc a b) hsub
    have hlo : ∀ s ∈ D'.J, D'.G m < s := fun s hs => hma.trans_le hs.1
    have hG' : D'.AllG5 := fun s hs u hu hv => hG s (hsub hs) u (fun n => hsub (hu n)) hv
    have hs' : D'.LevelSpan := fun s hs => hspan s (hsub hs)
    have hnorm := (D'.local_G5_norm m hm hlo hs' hdense hquot hc).1 hG'
    have hw := (D'.local_norm_weak_iff m hm hlo hc).1 hnorm x
    exact ((hw r ⟨ha.le,hb.le⟩).continuousAt (Icc_mem_nhds ha hb)).continuousWithinAt
  · intro hw r hr u hu hlim
    have hdist (s : ℝ) (hs : s ∈ D.J) (x : E) :
        Metric.infDist x (Submodule.span ℝ (D.Level s) : Set E) = |D.Z s x| := by
      obtain ⟨a,b,ha,hb,hsub,m,hm,p,hp,hma,hbp⟩ := D.brackets hI s hs
      let D' := D.restrict (Icc a b) hsub
      have hlo : ∀ t ∈ D'.J, D'.G m < t := fun t ht => hma.trans_le ht.1
      have hs' : D'.LevelSpan := fun t ht => hspan t (hsub ht)
      change Metric.infDist x (Submodule.span ℝ (D'.Level s) : Set E) = |D'.Z s x|
      rw [← Metric.infDist_closure, D'.close_span_level m hm hlo hs' hdense s ⟨ha.le,hb.le⟩,
        hquot _ (D'.normOne s ⟨ha.le,hb.le⟩)]
    obtain ⟨a,b,ha,hb,hsub,m,hm,p,hp,hma,hbp⟩ := D.brackets hI r hr
    have hm' := (D.neg r hr m hm).2 (hma.trans ha)
    have hu' : Tendsto u atTop (𝓝[D.J] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hu⟩
    refine ⟨m,Submodule.subset_span hm,fun h => hm'.ne ((hspan r hr m).1 h).2,?_⟩
    have h := ((hw m r hr).tendsto.comp hu').abs
    have heq : (fun n => Metric.infDist m (Submodule.span ℝ (D.Level (u n)) : Set E)) =
        fun n => |D.Z (u n) m| := funext (fun n => hdist _ (hu n) m)
    rw [heq,hdist r hr m]
    exact h

end Family
end
end Steinwart
