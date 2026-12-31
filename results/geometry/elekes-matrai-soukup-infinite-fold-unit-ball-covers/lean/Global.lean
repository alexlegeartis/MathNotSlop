import Tangent
import Mathlib.Topology.Metrizable.Basic

namespace EMS
open Set Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Axes
variable (A : Axes ι)

/-- The extra countable centres are filtered by exact avoidance of the
original witness. Thus any two-colouring covering the whole space in
both colours also covers the witness using only the tree centres. -/
noncomputable def completeCenters (D : Set (E ι)) : Set (E ι) :=
  A.treeCenters ∪ ((D∪A.special)∩{c | A.Safe c})
lemma complete_countable {D : Set (E ι)} (hD : D.Countable) : (A.completeCenters D).Countable :=
  A.tree_countable.union ((hD.union A.special_countable).mono inter_subset_left)
lemma complete_infinite {D : Set (E ι)} (hD : Dense D) (x : E ι) :
    (At (A.completeCenters D) x).Infinite := by
  by_cases hx : x∈A.witness
  · exact (A.tree_infinite_witness hx).mono (at_mono subset_union_left x)
  · by_cases hK : x∈A.wholeCompact
    · exact (A.extra_infinite ⟨hK,hx⟩).mono (at_mono (by
        intro c hc
        exact Or.inr ⟨Or.inr hc.1,hc.2⟩) x)
    · obtain ⟨c,ε,hε,h⟩ := A.outside_safe_open x hK
      exact (A.dense_ball_infinite hD c hε).mono (by
        intro z hz
        obtain ⟨hs,hx⟩ := h z hz.1
        exact ⟨Or.inr ⟨Or.inl hz.2,hs⟩,hx⟩)
lemma complete_no_color {D : Set (E ι)} (color : E ι→Bool) :
    ¬(∀ x : E ι,∀ b : Bool,∃ c∈A.completeCenters D,x∈Metric.closedBall c 1 ∧ color c=b) := by
  intro h
  apply A.tree_obstruction color
  intro x hx b
  obtain ⟨c,hc,hxC,hcol⟩ := h x b
  rcases hc with hct|hcs
  · exact ⟨c,hct,hxC,hcol⟩
  · exact False.elim (not_lt_of_ge hxC (hcs.2 x hx))

end Axes

/-- Distinct centres in Euclidean space have distinct closed unit balls. -/
lemma unit_ball_injective : Function.Injective (fun c : E ι=>Metric.closedBall c 1) := by
  intro c d h
  change Metric.closedBall c 1=Metric.closedBall d 1 at h
  by_contra hn
  let v : E ι := c-d
  have hv : 0<‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let r : ℝ := 1/‖v‖
  have hr : 0<r := by dsimp [r]; positivity
  have hrv : r*‖v‖=1 := by dsimp [r]; field_simp
  let z := c+r • v
  have hzc : z-c=r • v := by dsimp [z]; abel
  have hzd : z-d=(1+r)•v := by dsimp [z]; rw [add_smul,one_smul]; dsimp [v]; abel
  have hz : z∈Metric.closedBall c 1 := by
    rw [Metric.mem_closedBall,dist_eq_norm,hzc,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hrv]
  have hz' : z∈Metric.closedBall d 1 := h ▸ hz
  rw [Metric.mem_closedBall,dist_eq_norm,hzd,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1+r),add_mul,one_mul,hrv] at hz'
  linarith

lemma unit_ball_translate (c : E ι) : Metric.closedBall c 1 = (fun u : E ι=>c+u) '' Metric.closedBall 0 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨x-c,?_,by abel⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using hx
  · rintro ⟨u,hu,rfl⟩
    have he : c+u-c=u := by abel
    simpa [Metric.mem_closedBall,dist_eq_norm,he] using hu

/-- Exact ordinary two-cover decomposition: no multiplicity requirement
on either subcover. -/
def TwoCover (F : Set (Set (E ι))) : Prop :=
  ∃ U V : Set (Set (E ι)),U∪V=F ∧ Disjoint U V ∧
    (∀ x : E ι,∃ B∈U,x∈B) ∧ (∀ x : E ι,∃ B∈V,x∈B)

/-- Even if “two disjoint subcovers” is read as not necessarily
exhausting the original family, this is equivalent to a partition:
assign all unused members to the first subcover. -/
theorem twoCover_iff_disjoint_subcovers (F : Set (Set (E ι))) : TwoCover F ↔
    ∃ U V : Set (Set (E ι)),U⊆F ∧ V⊆F ∧ Disjoint U V ∧
      (∀ x : E ι,∃ B∈U,x∈B) ∧ (∀ x : E ι,∃ B∈V,x∈B) := by
  constructor
  · rintro ⟨U,V,he,hd,hU,hV⟩
    exact ⟨U,V,he ▸ subset_union_left,he ▸ subset_union_right,hd,hU,hV⟩
  · rintro ⟨U,V,hUF,hVF,hd,hU,hV⟩
    refine ⟨F\V,V,?_,?_,?_,hV⟩
    · ext B
      constructor
      · rintro (h|h); exact h.1; exact hVF h
      · intro h
        by_cases hv : B∈V
        · exact Or.inr hv
        · exact Or.inl ⟨h,hv⟩
    · exact Set.disjoint_left.mpr fun _ h hv=>h.2 hv
    · intro x
      obtain ⟨B,hB,hx⟩ := hU x
      exact ⟨B,⟨hUF hB,fun hv=>Set.disjoint_left.mp hd hB hv⟩,hx⟩

/-- The full theorem, for every finite real Euclidean space containing
four distinct coordinate axes. The family of balls is a set, and its
infinite multiplicities are those of distinct balls. -/
theorem exact_cover_axes (A : Axes ι) :
    ∃ F : Set (Set (E ι)), F.Countable ∧
      (∀ B∈F,∃ c : E ι,B=Metric.closedBall c 1) ∧
      (∀ x : E ι,{B∈F | x∈B}.Infinite) ∧ ¬TwoCover F := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (E ι)
  let C := A.completeCenters D
  let f : E ι→Set (E ι) := fun c=>Metric.closedBall c 1
  let F := f '' C
  refine ⟨F,(A.complete_countable hDc).image f,?_,?_,?_⟩
  · rintro B ⟨c,hc,rfl⟩
    exact ⟨c,rfl⟩
  · intro x
    exact ((A.complete_infinite hDd x).image (unit_ball_injective (ι:=ι)).injOn).mono (by
      rintro B ⟨c,hc,rfl⟩
      exact ⟨⟨c,hc.1,rfl⟩,hc.2⟩)
  · rintro ⟨U,V,hUV,hd,hU,hV⟩
    let color : E ι→Bool := fun c=>if f c∈U then true else false
    apply A.complete_no_color (D:=D) color
    intro x b
    cases b
    · obtain ⟨B,hB,hxB⟩ := hV x
      have hBF : B∈F := by rw [←hUV]; exact Or.inr hB
      obtain ⟨c,hc,rfl⟩ := hBF
      have hnot : f c∉U := fun hu=>Set.disjoint_left.mp hd hu hB
      exact ⟨c,hc,hxB,by simp [color,hnot]⟩
    · obtain ⟨B,hB,hxB⟩ := hU x
      have hBF : B∈F := by rw [←hUV]; exact Or.inl hB
      obtain ⟨c,hc,rfl⟩ := hBF
      exact ⟨c,hc,hxB,by simp [color,hB]⟩

/-- Ordinary finite dimensions n≥4, exactly as the written result. -/
theorem indecomposable_infinite_unit_ball_cover (n : ℕ) (hn : 4≤n) :
    ∃ F : Set (Set (EuclideanSpace ℝ (Fin n))), F.Countable ∧
      (∀ B∈F,∃ c : EuclideanSpace ℝ (Fin n),B=Metric.closedBall c 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),{B∈F | x∈B}.Infinite) ∧ ¬TwoCover F := by
  let A : Axes (Fin n) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,
    by intro h; exact (by decide : (0:ℕ)≠1) (congrArg Fin.val h),
    by intro h; exact (by decide : (0:ℕ)≠2) (congrArg Fin.val h),
    by intro h; exact (by decide : (0:ℕ)≠3) (congrArg Fin.val h),
    by intro h; exact (by decide : (1:ℕ)≠2) (congrArg Fin.val h),
    by intro h; exact (by decide : (1:ℕ)≠3) (congrArg Fin.val h),
    by intro h; exact (by decide : (2:ℕ)≠3) (congrArg Fin.val h)⟩
  exact exact_cover_axes A

/-- Literally the translates-of-the-unit-ball wording of Problem 8.6(2).
This is the same family as the closed-ball formulation, not an extra claim. -/
theorem indecomposable_infinite_unit_ball_translate_cover (n : ℕ) (hn : 4≤n) :
    ∃ F : Set (Set (EuclideanSpace ℝ (Fin n))), F.Countable ∧
      (∀ B∈F,∃ c : EuclideanSpace ℝ (Fin n),
        B=(fun u : EuclideanSpace ℝ (Fin n)=>c+u) '' Metric.closedBall 0 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),{B∈F | x∈B}.Infinite) ∧ ¬TwoCover F := by
  obtain ⟨F,hFc,hball,hi,hnc⟩ := indecomposable_infinite_unit_ball_cover n hn
  refine ⟨F,hFc,?_,hi,hnc⟩
  intro B hB
  obtain ⟨c,rfl⟩ := hball B hB
  exact ⟨c,unit_ball_translate c⟩

end EMS
