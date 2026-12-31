import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Baz
open Set Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric-geometric description of a nonempty compact convex Euclidean body
of width d: distances are bounded by d and each unit direction realizes a
diameter vector. The equivalence to the support-width definition follows below. -/
structure WB (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℝ) where
  K : Set E
  compact : IsCompact K
  nonempty : K.Nonempty
  convex : Convex ℝ K
  bound : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ d
  antipodal : ∀ u : E, ‖u‖=1 → ∃ x ∈ K, ∃ y ∈ K, x-y=d • u

def Maximizes (K : Set E) (u x : E) : Prop :=
  x ∈ K ∧ ∀ z ∈ K, ⟪z,u⟫_ℝ ≤ ⟪x,u⟫_ℝ

/-- A diameter pair gives a quantitative support gap. -/
lemma gap_of_diameter {d : ℝ} (hd : 0<d) (A : WB E d)
    {u x y z : E} (hu : ‖u‖=1) (hy : y ∈ A.K)
    (hz : z ∈ A.K) (hxy : x-y=d • u) :
    ‖z-x‖^2 ≤ 2*d*(⟪x,u⟫_ℝ-⟪z,u⟫_ℝ) := by
  have he : z-x+d • u=z-y := by rw [←hxy]; abel
  have hn : ‖d • u‖=d := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hd,hu]
  have hsq : ‖z-y‖^2 ≤ d^2 := by
    have h := A.bound z hz y hy
    rw [dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  rw [←he,norm_add_sq_real,hn,real_inner_smul_right,inner_sub_left] at hsq
  nlinarith

lemma support_of_diameter {d : ℝ} (hd : 0<d) (A : WB E d)
    {u x y : E} (hu : ‖u‖=1) (hx : x∈A.K) (hy : y∈A.K)
    (hxy : x-y=d • u) : Maximizes A.K u x := by
  refine ⟨hx,fun z hz => ?_⟩
  have hh := gap_of_diameter hd A hu hy hz hxy
  have hh' : 0 ≤ 2*d*(⟪x,u⟫_ℝ-⟪z,u⟫_ℝ) := (sq_nonneg _).trans hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh' (by positivity))

noncomputable def plus {d : ℝ} (A : WB E d) (u : E) (hu : ‖u‖=1) : E :=
  Classical.choose (A.antipodal u hu)

lemma plus_data {d : ℝ} (A : WB E d) (u : E) (hu : ‖u‖=1) :
    plus A u hu ∈ A.K ∧ ∃ y ∈ A.K, plus A u hu-y=d • u :=
  Classical.choose_spec (A.antipodal u hu)

lemma plus_max {d : ℝ} (hd : 0<d) (A : WB E d) (u : E) (hu : ‖u‖=1) :
    Maximizes A.K u (plus A u hu) := by
  obtain ⟨hx,y,hy,he⟩ := plus_data A u hu
  exact support_of_diameter hd A hu hx hy he

lemma plus_gap {d : ℝ} (hd : 0<d) (A : WB E d) (u : E) (hu : ‖u‖=1)
    {z : E} (hz : z∈A.K) :
    ‖z-plus A u hu‖^2 ≤ 2*d*(⟪plus A u hu,u⟫_ℝ-⟪z,u⟫_ℝ) := by
  obtain ⟨_,y,hy,he⟩ := plus_data A u hu
  exact gap_of_diameter hd A hu hy hz he

lemma max_unique {d : ℝ} (hd : 0<d) (A : WB E d) (u : E) (hu : ‖u‖=1)
    {x : E} (hx : Maximizes A.K u x) : x=plus A u hu := by
  have hg := plus_gap hd A u hu hx.1
  have hm := hx.2 _ (plus_max hd A u hu).1
  have hh : ‖x-plus A u hu‖=0 := by
    by_contra hn
    have hp : 0<‖x-plus A u hu‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤2*d by positivity) (sub_nonpos.mpr hm)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hh)

lemma antipode {d : ℝ} (hd : 0<d) (A : WB E d) (u : E) (hu : ‖u‖=1) :
    plus A u hu - plus A (-u) (by simpa using hu) = d • u := by
  obtain ⟨hx,y,hy,he⟩ := plus_data A u hu
  have he' : y-plus A u hu=d • (-u) := by rw [smul_neg,←he]; abel
  have hmax := support_of_diameter hd A (show ‖-u‖=1 by simpa using hu) hy hx he'
  rw [←max_unique hd A (-u) (by simpa using hu) hmax]
  exact he

/-- The traditional width condition via support maxima in opposite directions. -/
def HasWidth (K : Set E) (d : ℝ) : Prop :=
  ∀ u : E, ‖u‖=1 → ∃ x y : E,
    Maximizes K u x ∧ Maximizes K (-u) y ∧ ⟪x-y,u⟫_ℝ=d

lemma WB.hasWidth {d : ℝ} (hd : 0<d) (A : WB E d) : HasWidth A.K d := by
  intro u hu
  refine ⟨plus A u hu, plus A (-u) (by simpa using hu), plus_max hd A u hu,
    plus_max hd A (-u) (by simpa using hu), ?_⟩
  rw [antipode hd A u hu,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  ring

lemma width_bound {K : Set E} {d : ℝ} (hd : 0<d) (hw : HasWidth K d)
    {x y : E} (hx : x∈K) (hy : y∈K) : dist x y ≤ d := by
  by_cases he : x=y
  · simp [he,hd.le]
  let u := ‖x-y‖⁻¹ • (x-y)
  have hn : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hn,hn.ne']
  obtain ⟨a,b,ha,hb,hab⟩ := hw u hu
  have h1 := ha.2 x hx
  have h2 := hb.2 y hy
  rw [inner_neg_right,inner_neg_right] at h2
  rw [inner_sub_left] at hab
  have heq : ⟪x-y,u⟫_ℝ=‖x-y‖ := by
    rw [show u=‖x-y‖⁻¹ • (x-y) by rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [hn.ne']
  rw [inner_sub_left] at heq
  rw [dist_eq_norm]
  linarith

lemma width_diameter {K : Set E} {d : ℝ} (hd : 0<d) (hw : HasWidth K d)
    {u : E} (hu : ‖u‖=1) : ∃ x∈K, ∃ y∈K, x-y=d • u := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hw u hu
  refine ⟨x,hx.1,y,hy.1,?_⟩
  have hnorm := width_bound hd hw hx.1 hy.1
  rw [dist_eq_norm] at hnorm
  have hsq : ‖x-y‖^2 ≤ d^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
  have hn : ‖d • u‖=d := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hd,hu]
  have hl := real_inner_le_norm (x-y) u
  rw [hxy,hu,mul_one] at hl
  have he : ‖(x-y)-d • u‖^2=0 := by
    rw [norm_sub_sq_real,hn,real_inner_smul_right,hxy,le_antisymm hnorm hl]
    ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg ((x-y)-d • u)]

def ofWidth {K : Set E} {d : ℝ} (hd : 0<d) (hc : IsCompact K)
    (hn : K.Nonempty) (hv : Convex ℝ K) (hw : HasWidth K d) : WB E d :=
  ⟨K,hc,hn,hv,fun _ hx _ hy => width_bound hd hw hx hy, fun _ hu => width_diameter hd hw hu⟩

lemma haus_finite {d : ℝ} (A B : WB E d) : hausdorffEDist A.K B.K ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty A.compact.isBounded B.compact.isBounded

lemma near_exists {d : ℝ} (A B : WB E d) {r : ℝ}
    (h : hausdorffDist A.K B.K < r) {x : E} (hx : x∈A.K) :
    ∃ y∈B.K, dist x y < r :=
  exists_dist_lt_of_hausdorffDist_lt hx h (haus_finite A B)

end Baz
