import Dimensions
namespace LowerAssouad
open Set MeasureTheory
noncomputable section

/-- Uniform doubling, a stronger property than finite doubling. -/
def finitelyDoubling : Prop :=
  ∃ N : ℕ, ∀ (x : F) (r : ℝ), 0<r →
    ∃ centers : Finset F, covers x (2*r) r centers ∧ centers.card≤N

/-- Annulus version of uniform perfectness in the actual subspace metric. -/
def uniformlyPerfect : Prop :=
  ∃ K : ℝ, 1<K ∧ ∀ (x : F) (R : ℝ), 0<R →
    (∃ y : F, R<dist x y) →
    ∃ z : F, R/K<dist x z ∧ dist x z≤R

theorem F_doubling : finitelyDoubling := by
  classical
  obtain ⟨ht,C,hC,H⟩ := upper_s
  obtain ⟨N,hN⟩ := exists_nat_ge (C*(2:ℝ)^sDim+3)
  refine ⟨N,?_⟩
  intro x r hr
  by_cases hsmall : 2*r<Metric.diam F
  · obtain ⟨S,hS,hcard⟩ := H x r (2*r) hr (by linarith) hsmall
    have he : 2*r/r=(2:ℝ) := by field_simp
    rw [he] at hcard
    refine ⟨S,hS,?_⟩
    have h := hcard.trans (show C*(2:ℝ)^sDim≤N by linarith)
    exact_mod_cast h
  · have hr5 : (1/5:ℝ)≤r := by
      have h := F_diam_lower
      linarith
    let D := desc (walk root []) 1
    have hv : valid root [] := by trivial
    let S := D.attach.image (descPoint [] hv 1)
    refine ⟨S,?_,?_⟩
    · intro y hy
      obtain ⟨w,hw,hyw⟩ := F_level y.property 1
      let ww : ↥D := ⟨w,hw⟩
      refine ⟨descPoint [] hv 1 ww,Finset.mem_image.mpr ⟨ww,by simp,rfl⟩,?_⟩
      have H' := cyl_diam (v:=[]++w) (by change (y:ℝ) ∈ interval ([]++w); simpa using hyw) (descPoint_mem [] hv 1 ww)
      have he : ([]++w).length=1 := by simpa using (mem_desc.mp hw).1
      exact H'.trans (by rw [he]; simpa [scale] using hr5)
    · have hcard : S.card≤D.card := Finset.card_image_le.trans_eq Finset.card_attach
      have hD : D.card≤3 := by simpa [D,LowerAssouad.N,walk] using (N_upper root 1)
      have hpos : 0≤C*(2:ℝ)^sDim := by positivity
      have h3 : (3:ℝ)≤(N:ℝ) := by linarith
      have h3' : 3≤N := by exact_mod_cast h3
      exact hcard.trans (hD.trans h3')

theorem F_uniformly_perfect : uniformlyPerfect := by
  refine ⟨50,by norm_num,?_⟩
  intro x R hR houtside
  obtain ⟨y,hy⟩ := houtside
  have hdiam : dist x y≤Metric.diam F :=
    Metric.dist_le_diam_of_mem F_compact.isBounded x.property y.property
  have hR1 : R≤1 := (hy.trans_le (hdiam.trans F_diam_upper)).le
  obtain ⟨k,hk,hk'⟩ := depth_below hR hR1
  obtain ⟨v,hv,hxv⟩ := F_level x.property k
  have hvl := (mem_desc.mp hv).1
  obtain ⟨a,b,ha,hb,hab⟩ := cyl_child_distinct (mem_desc.mp hv).2
  have hA : dist x a≤R := (cyl_diam hxv (cyl_nested v [0] ha)).trans (by simpa [hvl] using hk)
  have hB : dist x b≤R := (cyl_diam hxv (cyl_nested v [1] hb)).trans (by simpa [hvl] using hk)
  have hsep := cyl_sep (by simp : (v++[0]).length=(v++[1]).length) (by simp) ha hb
  simp only [List.length_append,List.length_singleton,hvl,scale_succ] at hsep
  by_cases hxa : R/50<dist x a
  · exact ⟨a,hxa,hA⟩
  · refine ⟨b,?_,hB⟩
    by_contra hxb
    have htri := dist_triangle a x b
    rw [dist_comm a x] at htri
    push_neg at hxa hxb
    linarith

/-- The full Euclidean result answers both original existence questions,
with actual finite measures, not an abstract tree-mass model. -/
theorem euclidean_result :
    F.Nonempty ∧ F⊆Icc (0:ℝ) 1 ∧ IsCompact F ∧ Perfect F ∧
    lowerDim=sDim ∧ upperDim=sDim ∧
    ∀ (μ : Measure F) [IsFiniteMeasure μ], FullSupport μ → regDim μ<sDim :=
  ⟨F_nonempty,F_subset_unit,F_compact,F_perfect,lowerDim_eq,upperDim_eq,regDim_lt⟩

theorem metric_result :
    IsComplete F ∧ finitelyDoubling ∧ uniformlyPerfect ∧ lowerDim=sDim ∧
    ∀ (μ : Measure F) [IsFiniteMeasure μ], FullSupport μ → regDim μ<lowerDim := by
  refine ⟨F_complete,F_doubling,F_uniformly_perfect,lowerDim_eq,?_⟩
  intro μ inst hs
  rw [lowerDim_eq]
  exact regDim_lt μ hs

#print axioms F_doubling
#print axioms F_uniformly_perfect
#print axioms euclidean_result
#print axioms metric_result
end
end LowerAssouad
