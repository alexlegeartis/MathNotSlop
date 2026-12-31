import Witness
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

abbrev Vec (n:ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n:ℕ) := Metric.sphere (0:Vec n) 1
abbrev Radius (n:ℕ) := Sphere n → ℝ

theorem norm_sphere {n:ℕ} (v:Sphere n) : ‖(v:Vec n)‖=1 := by
  simpa [Metric.mem_sphere,dist_zero_right] using v.property

instance sphereCompact (n:ℕ) : CompactSpace (Sphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def opp {n:ℕ} (v:Sphere n) : Sphere n :=
  ⟨-(v:Vec n),by rw [Metric.mem_sphere,dist_zero_right,norm_neg,norm_sphere]⟩

def latitude {n:ℕ} (a v:Sphere n) : ℝ := |⟪(a:Vec n),(v:Vec n)⟫_ℝ|

theorem lat_nonneg {n:ℕ} (a v:Sphere n) : 0≤latitude a v := abs_nonneg _
theorem lat_le {n:ℕ} (a v:Sphere n) : latitude a v≤1 := by
  unfold latitude
  have h:=abs_real_inner_le_norm (a:Vec n) (v:Vec n)
  rwa [norm_sphere a,norm_sphere v,one_mul] at h

theorem lat_cont {n:ℕ} (a:Sphere n) : Continuous (latitude a) := by
  unfold latitude
  exact (continuous_const.inner continuous_subtype_val).abs

theorem lat_opp {n:ℕ} (a v:Sphere n) : latitude a (opp v)=latitude a v := by
  simp [latitude,opp,inner_neg_right]

/-- Concrete Euclidean body determined by its radial function.
The scaling factor is included in actual point membership. -/
def radialSet {n:ℕ} (ρ:Radius n) (r:ℝ) : Set (Vec n) :=
  {x|∃ v:Sphere n,∃ t:ℝ, 0≤t ∧ t≤r*ρ v ∧ x=t•(v:Vec n)}

theorem radial_rescale {n:ℕ} (ρ:Radius n) (r c:ℝ) :
    radialSet (fun v=>c*ρ v) r=radialSet ρ (r*c) := by
  unfold radialSet
  simp only [mul_assoc]

theorem radial_dilate {n:ℕ} (ρ:Radius n) {r:ℝ} (hr:0<r) :
    radialSet ρ r=(fun x:Vec n=>r•x) '' radialSet ρ 1 := by
  ext x
  constructor
  · rintro ⟨v,t,ht0,ht,hx⟩
    refine ⟨(t/r)•(v:Vec n),⟨v,t/r,div_nonneg ht0 hr.le,?_,rfl⟩,?_⟩
    · rw [one_mul,div_le_iff₀ hr]
      linarith
    · change r • ((t/r) • (v:Vec n)) = x
      rw [smul_smul,mul_div_cancel₀ t hr.ne',←hx]
  · rintro ⟨y,⟨v,t,ht0,ht,rfl⟩,rfl⟩
    rw [one_mul] at ht
    exact ⟨v,r*t,mul_nonneg hr.le ht0,mul_le_mul_of_nonneg_left ht hr.le,smul_smul ..⟩

def unitVec {n:ℕ} (x:Vec n) (hx:x≠0) : Sphere n :=
  ⟨‖x‖⁻¹•x, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem unit_decomp {n:ℕ} (x:Vec n) (hx:x≠0) : ‖x‖ • (unitVec x hx:Vec n)=x := by
  change ‖x‖ • (‖x‖⁻¹•x)=x
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

theorem radial_compact {n:ℕ} {ρ:Radius n} (hρ:Continuous ρ) (hp:∀v,0<ρ v) :
    IsCompact (radialSet ρ 1) := by
  let f:Sphere n×Icc (0:ℝ) 1→Vec n:=fun p=>((p.2:ℝ)*ρ p.1)•(p.1:Vec n)
  have he: radialSet ρ 1=range f:=by
    ext x; constructor
    · rintro ⟨v,t,h0,ht,rfl⟩
      rw [one_mul] at ht
      refine ⟨(v,⟨t/ρ v,div_nonneg h0 (hp v).le,(div_le_iff₀ (hp v)).2 (by simpa using ht)⟩),?_⟩
      dsimp [f]
      rw [div_mul_cancel₀ t (hp v).ne']
    · rintro ⟨⟨v,q⟩,rfl⟩
      exact ⟨v,(q:ℝ)*ρ v,mul_nonneg q.property.1 (hp v).le,by rw [one_mul]; exact mul_le_of_le_one_left (hp v).le q.property.2,rfl⟩
  rw [he]
  apply isCompact_range
  exact ((continuous_subtype_val.comp continuous_snd).mul (hρ.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_fst)

theorem radial_origin {n:ℕ} (a:Sphere n) {ρ:Radius n} {η:ℝ} (hη:0<η) (hρ:∀v,η≤ρ v) :
    (0:Vec n)∈interior (radialSet ρ 1) := by
  apply mem_interior_iff_mem_nhds.mpr
  rw [Metric.mem_nhds_iff]
  refine ⟨η,hη,?_⟩
  intro x hx
  have hxlt:‖x‖<η:=by simpa [Metric.mem_ball,dist_zero_right] using hx
  by_cases h:x=0
  · subst x
    exact ⟨a,0,le_refl _,by rw [one_mul]; exact hη.le.trans (hρ _),by simp⟩
  · refine ⟨unitVec x h,‖x‖,norm_nonneg _,by rw [one_mul]; exact hxlt.le.trans (hρ _),(unit_decomp x h).symm⟩

theorem radial_symm {n:ℕ} {ρ:Radius n} (he:∀v,ρ (opp v)=ρ v) {r:ℝ} :
    ∀ x∈radialSet ρ r,-x∈radialSet ρ r := by
  rintro x ⟨v,t,ht0,ht,rfl⟩
  exact ⟨opp v,t,ht0,by rw [he]; exact ht,by simp [opp,smul_neg]⟩

/-- Literal geometry of a compact, convex, origin-symmetric body
with origin in its Euclidean interior. -/
structure Body {n:ℕ} (K:Set (Vec n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  origin : (0:Vec n)∈interior K
  symmetric : ∀ x∈K,-x∈K

/-- A concrete local smooth defining-function criterion for strictly
positive principal curvatures, using an outward gradient and positive
second derivative on every nonzero tangent direction. -/
def SmoothBoundary {n:ℕ} (K:Set (Vec n)) : Prop :=
  ∃ (U:Set (Vec n)) (F:Vec n→ℝ), IsOpen U ∧ frontier K⊆U ∧
    ContDiffOn ℝ ∞ F U ∧ (∀x∈U, x∈K ↔ F x≤0) ∧
    (∀x∈frontier K, fderiv ℝ F x≠0 ∧
      ∀y:Vec n, y≠0 → fderiv ℝ F x y=0 →
        0 < iteratedFDeriv ℝ 2 F x (fun _=>y))

structure StrongRadial {n:ℕ} (ρ:Radius n) : Prop where
  cont : Continuous ρ
  positive : ∀ v,0<ρ v
  even : ∀ v,ρ (opp v)=ρ v
  body : Body (radialSet ρ 1)
  curvature : SmoothBoundary (radialSet ρ 1)

def Hyper {n:ℕ} (u:Sphere n) : Submodule ℝ (Vec n) :=
  LinearMap.ker (innerSL ℝ (u:Vec n)).toLinearMap

abbrev Equator {n:ℕ} (u:Sphere n) := Metric.sphere (0:Hyper u) 1

instance equatorCompact {n:ℕ} (u:Sphere n) : CompactSpace (Equator u) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def eqIncl {n:ℕ} {u:Sphere n} (v:Equator u) : Sphere n :=
  ⟨((v:Hyper u):Vec n),by
    have h:‖(v:Hyper u)‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using v.property
    rw [Metric.mem_sphere,dist_zero_right]
    exact h⟩

theorem eqIncl_cont {n:ℕ} (u:Sphere n) : Continuous (@eqIncl n u) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_subtype_val

theorem eqIncl_orth {n:ℕ} {u:Sphere n} (v:Equator u) :
    ⟪(u:Vec n),(eqIncl v:Vec n)⟫_ℝ=0 := by
  have h:((v:Hyper u):Vec n)∈Hyper u:=(v:Hyper u).property
  exact h

end
end MZ
