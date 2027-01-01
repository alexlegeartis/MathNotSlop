import EuclidClaims
import Normal
import Charts
open scoped InnerProductSpace
namespace Larman
noncomputable section

def FE (x : E4) : ℝ := F (e.symm x)
def gradE (x : E4) : E4 := e (grad (e.symm x))
def normalE (x : E4) : E4 := e (unitNormal (e.symm x))
def II_E (x v : E4) : ℝ := secondForm (e.symm x) (e.symm v)
lemma KE_formula (x : E4) : x∈KE ↔ x 0^2+x 1^2+x 2^2+x 3^2+(x 0^2+x 1^2)^2≤1 := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [mem_KE]
  change F y ≤ 1 ↔ y.1^2+y.2.1^2+y.2.2.1^2+y.2.2.2^2+(y.1^2+y.2.1^2)^2≤1
  unfold F a b
  ring_nf
theorem KE_sublevel : KE = {x | FE x≤1} := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [mem_KE]
  simp only [Set.mem_setOf_eq,FE,e.symm_apply_apply]
  rfl
lemma frontier_KE_image : e '' frontier K=frontier KE := e.toHomeomorph.image_frontier K
@[simp] lemma front_KE (x : V) : e x∈frontier KE ↔ x∈frontier K := by
  rw [← frontier_KE_image]
  constructor
  · rintro ⟨y,hy,H⟩
    exact e.injective H ▸ hy
  · exact fun h => ⟨x,h,rfl⟩
theorem frontier_KE_level : frontier KE={x | FE x=1} := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [front_KE,frontier_level]
  simp [FE]
theorem FE_cd : ContDiff ℝ ⊤ FE := smooth_F.comp e.symm.contDiff
lemma FE_line_deriv (x v : E4) (t : ℝ) :
    HasDerivAt (fun t => FE (x+t • v)) ⟪gradE (x+t • v),v⟫_ℝ t := by
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective v
  simpa only [FE,gradE,← map_smul e,← map_add e,e.symm_apply_apply,coord_inner]
    using F_line_deriv x v t
theorem FE_gradient (x v : E4) : fderiv ℝ FE x v = ⟪gradE x,v⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    have H := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v)
    change HasDerivAt (fun t : ℝ => x+t • v) (0+(1:ℝ) • v) 0 at H
    simpa only [one_smul,zero_add] using H
  have hF := (FE_cd.differentiable (by simp) x).hasFDerivAt
  have hcomp := hF.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  have h1 := (FE_line_deriv x v 0).deriv
  have h2 := hcomp.deriv
  simpa [Function.comp_def] using h2.symm.trans h1
theorem FE_regular {x : E4} (hx : x∈frontier KE) : fderiv ℝ FE x ≠ 0 := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [front_KE,frontier_level] at hx
  have h : F y=1 := hx
  intro H
  have E := FE_gradient (e y) (e (grad y))
  rw [H,ContinuousLinearMap.zero_apply] at E
  simp only [gradE,e.symm_apply_apply,coord_inner] at E
  exact grad_nonzero h (eq_zero_of_dot_zero E.symm)
theorem normalE_unit {x : E4} (hx : x∈frontier KE) : ⟪normalE x,normalE x⟫_ℝ=1 := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [front_KE,frontier_level] at hx
  simpa only [normalE,e.symm_apply_apply,coord_inner] using normal_unit (show F y=1 from hx)
theorem normalE_outward {x : E4} (hx : x∈frontier KE) : 0<⟪normalE x,x⟫_ℝ := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [front_KE,frontier_level] at hx
  simpa only [normalE,e.symm_apply_apply,coord_inner] using normal_outward (show F y=1 from hx)
theorem E_positive_curvature {x v : E4} (hx : x∈frontier KE)
    (htan : fderiv ℝ FE x v=0) (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => ⟪normalE (x+t • v),v⟫_ℝ) (II_E x v) 0 ∧
      0 < II_E x v := by
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective v
  rw [front_KE] at hx
  rw [FE_gradient] at htan
  simp only [gradE,e.symm_apply_apply,coord_inner] at htan
  have hv' : v ≠ 0 := by intro H; apply hv; rw [H,map_zero]
  have H := positive_normal_deriv hx ((fderiv_gradient x v).trans htan) hv'
  simpa only [II_E,normalE,← map_smul e,← map_add e,e.symm_apply_apply,coord_inner] using H
theorem E_smooth_chart {x : E4} (hx : x∈frontier KE) :
    ALocalGraph (e.symm x) ∨ ALocalGraph (swapA (e.symm x)) ∨
      BLocalGraph (e.symm x) ∨ BLocalGraph (swapB (e.symm x)) := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [front_KE] at hx
  simpa only [e.symm_apply_apply] using smooth_boundary hx
end
end Larman
