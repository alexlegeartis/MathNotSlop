import Circle
import Mathlib.Analysis.Convex.Basic
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def halfBody (A : Set H) : Set H := {x|∀a∈A,⟪a,x⟫_ℝ≤1}
def gaugeValues (A : Set H) (x : H) : Set ℝ := insert 0 ((fun a=>⟪a,x⟫_ℝ) '' A)
def gauge (A : Set H) (x : H) : ℝ := sSup (gaugeValues A x)
def radial (A : Set H) (x : H) : ℝ := (gauge A x)⁻¹

theorem halfBody_closed (A : Set H) : IsClosed (halfBody A) := by
  have he : halfBody A=⋂a∈A,{x|⟪a,x⟫_ℝ≤1} := by ext x; simp [halfBody]
  rw [he]
  exact isClosed_iInter fun a=>isClosed_iInter fun _=>isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem halfBody_convex (A : Set H) : Convex ℝ (halfBody A) := by
  intro x hx y hy a b ha hb hab v hv
  simp only [inner_add_right,real_inner_smul_right]
  calc
    _≤a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hx v hv) ha) (mul_le_mul_of_nonneg_left (hy v hv) hb)
    _=1 := by linarith

theorem gaugeValues_finite {A : Set H} (hA : A.Finite) (x : H) : (gaugeValues A x).Finite := (hA.image _).insert _
theorem gauge_nonneg {A : Set H} (hA : A.Finite) (x : H) : 0≤gauge A x :=
  le_csSup (gaugeValues_finite hA x).bddAbove (mem_insert _ _)
theorem inner_le_gauge {A : Set H} (hA : A.Finite) {a : H} (ha : a∈A) (x : H) : ⟪a,x⟫_ℝ≤gauge A x :=
  le_csSup (gaugeValues_finite hA x).bddAbove (mem_insert_of_mem _ (mem_image_of_mem _ ha))
theorem gauge_le {A : Set H} {x : H} {b : ℝ} (hb : 0≤b) (h : ∀a∈A,⟪a,x⟫_ℝ≤b) : gauge A x≤b := by
  apply csSup_le ⟨0,mem_insert _ _⟩
  rintro y (rfl|⟨a,ha,rfl⟩)
  · exact hb
  · exact h a ha

theorem gauge_union {A B : Set H} (hA : A.Finite) (hB : B.Finite) (x : H) :
    gauge (A∪B) x=max (gauge A x) (gauge B x) := by
  refine le_antisymm (gauge_le ((gauge_nonneg hA x).trans (le_max_left _ _)) ?_) (max_le ?_ ?_)
  · rintro a (ha|hb)
    · exact (inner_le_gauge hA ha x).trans (le_max_left _ _)
    · exact (inner_le_gauge hB hb x).trans (le_max_right _ _)
  · exact gauge_le (gauge_nonneg (hA.union hB) x) (fun a ha=>inner_le_gauge (hA.union hB) (Or.inl ha) x)
  · exact gauge_le (gauge_nonneg (hA.union hB) x) (fun a ha=>inner_le_gauge (hA.union hB) (Or.inr ha) x)

theorem gauge_insert {A : Set H} (hA : A.Finite) (v x : H) :
    gauge (insert v A) x=max (gauge A x) ⟪v,x⟫_ℝ := by
  refine le_antisymm (gauge_le ((gauge_nonneg hA x).trans (le_max_left _ _)) ?_) (max_le ?_ ?_)
  · rintro a (rfl|ha)
    · exact le_max_right _ _
    · exact (inner_le_gauge hA ha x).trans (le_max_left _ _)
  · exact gauge_le (gauge_nonneg (hA.insert v) x) (fun a ha=>inner_le_gauge (hA.insert v) (Or.inr ha) x)
  · exact inner_le_gauge (hA.insert v) (mem_insert _ _) x

theorem gauge_pos_of_bounded {A : Set H} (hA : A.Finite) (hb : IsBounded (halfBody A)) {x : H} (hx : x≠0) :
    0<gauge A x := by
  by_contra! h
  have hg (a : H) (ha : a∈A) : ⟪a,x⟫_ℝ≤0 := (inner_le_gauge hA ha x).trans h
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:H)
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  let r := (|R|+1)/‖x‖
  have hr : 0<r := by dsimp [r]; positivity
  have hz : r•x∈halfBody A := by intro a ha; rw [real_inner_smul_right]; linarith [mul_nonpos_of_nonneg_of_nonpos hr.le (hg a ha)]
  have H := hR hz
  change dist (r•x) 0≤R at H
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
  have he : r*‖x‖=|R|+1 := by dsimp [r]; field_simp
  linarith [le_abs_self R]

/-- Actual radial value of a bounded finite-halfspace body on a nonzero
ray. Membership along the ray is exactly the interval [0, radial]. -/
theorem ray_membership {A : Set H} (hA : A.Finite) (hb : IsBounded (halfBody A)) {x : H} (hx : x≠0)
    {r : ℝ} (hr : 0≤r) : r•x∈halfBody A↔r≤radial A x := by
  have hg := gauge_pos_of_bounded hA hb hx
  constructor
  · intro hm
    by_cases hr0 : r=0
    · rw [hr0]; exact inv_pos.mpr hg |>.le
    have hpos : 0<r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hle : gauge A x≤1/r := gauge_le (by positivity) (fun a ha=>by have H:=hm a ha; rw [real_inner_smul_right] at H; apply (le_div_iff₀ hpos).mpr; linarith)
    unfold radial
    rw [← one_div]; apply (le_div_iff₀ hg).mpr
    have H := (le_div_iff₀ hpos).mp hle
    linarith
  · intro h a ha
    rw [real_inner_smul_right]
    have H := mul_le_mul_of_nonneg_left (inner_le_gauge hA ha x) hr
    unfold radial at h
    calc
      _≤r*gauge A x := H
      _≤(gauge A x)⁻¹*gauge A x := mul_le_mul_of_nonneg_right h hg.le
      _=1 := inv_mul_cancel₀ hg.ne'

theorem gauge_lip_bound {A : Set H} (hA : A.Finite) {L : ℝ} (hL : 0≤L) (h : ∀a∈A,‖a‖≤L)
    (x y : H) : gauge A x≤gauge A y+L*‖x-y‖ := by
  apply gauge_le (by linarith [gauge_nonneg hA y,mul_nonneg hL (norm_nonneg (x-y))])
  intro a ha
  have H := real_inner_le_norm a (x-y)
  have H' := mul_le_mul_of_nonneg_right (h a ha) (norm_nonneg (x-y))
  rw [inner_sub_right] at H
  linarith [inner_le_gauge hA ha y]

theorem gauge_continuous {A : Set H} (hA : A.Finite) (h : ∀a∈A,‖a‖≤2) : Continuous (gauge A) := by
  apply (show LipschitzWith 2 (gauge A) from LipschitzWith.of_dist_le_mul fun x y=>?_).continuous
  rw [Real.dist_eq,abs_le,dist_eq_norm]
  have H := gauge_lip_bound hA (by norm_num : (0:ℝ)≤2) h x y
  have H' := gauge_lip_bound hA (by norm_num : (0:ℝ)≤2) h y x
  rw [norm_sub_rev] at H'
  change -(2*‖x-y‖)≤gauge A x-gauge A y ∧ gauge A x-gauge A y≤2*‖x-y‖
  constructor <;> linarith
end
end Bacher
