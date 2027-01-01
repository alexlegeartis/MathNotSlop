module
public import Charts
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

def mirror (Q : Tet) : Tet := ⟨-Q.B,by
  rw [Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) Q.nonsing⟩

theorem mirror_vertex (Q : Tet) (i : Fin 4) : (mirror Q).vertex i= -Q.vertex i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · rfl

theorem neg_ortho {R : M} (hR : Ortho R) : Ortho (-R) := by
  unfold Ortho at *
  simpa using hR

theorem neg_proper {R : M} (hR : Ortho R) (hd : R.det= -1) : Proper (-R) := by
  refine ⟨neg_ortho hR,?_⟩
  rw [Matrix.det_neg,hd]
  norm_num

theorem mirror_fit (P Q : Tet) (R : M) (t : V) :
    setFit P (mirror Q) R t ↔ setFit P Q (-R) t := by
  rw [fit_vertices,fit_vertices]
  unfold vertexFit
  simp [mirror_vertex,Matrix.mulVec_neg,Matrix.neg_mulVec]

/-- Reflection of the source accounts for exactly the other orientation
class. The optional proper-only test is relative to chosen coordinates. -/
theorem ortho_fit_split (P Q : Tet) :
    (∃ (R : M),Ortho R ∧ ∃ t,setFit P Q R t) ↔
      (∃ (R : M),Proper R ∧ ∃ t,setFit P Q R t) ∨
      (∃ (R : M),Proper R ∧ ∃ t,setFit P (mirror Q) R t) := by
  constructor
  · rintro ⟨R,hR,t,ht⟩
    rcases ortho_det hR with h|h
    · exact Or.inl ⟨R,⟨hR,h⟩,t,ht⟩
    · right
      refine ⟨-R,neg_proper hR h,t,?_⟩
      rw [mirror_fit,neg_neg]
      exact ht
  · rintro (⟨R,hR,t,ht⟩|⟨R,hR,t,ht⟩)
    · exact ⟨R,hR.1,t,ht⟩
    · exact ⟨-R,neg_ortho hR.1,t,(mirror_fit P Q R t).mp ht⟩

noncomputable def scaleTet (Q : Tet) (r : ℝ) (hr : 0<r) : Tet :=
  ⟨r • Q.B,by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hr)) Q.nonsing⟩

theorem scale_vertex (Q : Tet) (r : ℝ) (hr : 0<r) (i : Fin 4) :
    (scaleTet Q r hr).vertex i=r • Q.vertex i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · rfl

theorem support_scale (P Q : Tet) (R : M) (i : Fin 4) (r : ℝ) (hr : 0<r) :
    support P (scaleTet Q r hr) R i=r*support P Q R i := by
  apply le_antisymm
  · apply support_le
    intro j
    rw [scale_vertex,Matrix.mulVec_smul,dot_smul]
    exact mul_le_mul_of_nonneg_left (support_ge P Q R i j) hr.le
  · obtain ⟨j,hj⟩ := support_attain P Q R i
    rw [hj,←dot_smul,←Matrix.mulVec_smul,←scale_vertex Q r hr]
    exact support_ge P (scaleTet Q r hr) R i j

theorem energy_scale (P Q : Tet) (R : M) (r : ℝ) (hr : 0<r) :
    energy P (scaleTet Q r hr) R=r*energy P Q R := by
  unfold energy
  simp_rw [support_scale P Q R _ r hr,Finset.mul_sum]

/-- At the largest proper-rotation similarity scale 1/min E there is
a real translation realizing all four supports and one exposed edge. -/
theorem optimal_proper_scale (P Q : Tet) :
    ∃ (R : M) (r : ℝ) (hr : 0<r) (t : V),
      Proper R ∧ r=1/energy P Q R ∧ setFit P (scaleTet Q r hr) R t ∧
      (∀ i,support P (scaleTet Q r hr) R i+dot (P.normal i) t=bound i) ∧
      Exposed P (scaleTet Q r hr) R ∧
      ∀ (s : ℝ) (hs : 0<s) (S : M) (v : V),
      Proper S → setFit P (scaleTet Q s hs) S v → s≤r := by
  obtain ⟨R,hR,hm⟩ := proper_min P Q
  have hp := energy_positive P Q R hR.1
  let r := 1/energy P Q R
  have hr : 0<r := one_div_pos.mpr hp
  have hE : energy P (scaleTet Q r hr) R=1 := by rw [energy_scale]; exact one_div_mul_cancel (ne_of_gt hp)
  obtain ⟨t,ht⟩ := translation_all_contact P (scaleTet Q r hr) R hE
  have hfit : setFit P (scaleTet Q r hr) R t :=
    (fit_vertices P _ R t).mpr ((support_fit_iff P _ R t).mpr fun i=>(ht i).le)
  refine ⟨R,r,hr,t,hR,rfl,hfit,ht,?_,?_⟩
  · obtain ⟨i,j,k,hjk,hj,hk⟩ := minimizer_exposed P Q R hR hm
    refine ⟨i,j,k,hjk,?_,?_⟩ <;>
      rw [scale_vertex,Matrix.mulVec_smul,dot_smul,support_scale] <;> simp [hj,hk]
  · intro s hs S v hS hv
    have hh := (eliminate_translation P (scaleTet Q s hs) S).mp ⟨v,hv⟩
    rw [energy_scale] at hh
    apply (le_div_iff₀ hp).mpr
    exact (mul_le_mul_of_nonneg_left (hm S hS) hs.le).trans hh

#print axioms TetraGeom.ortho_fit_split
#print axioms TetraGeom.optimal_proper_scale
end TetraGeom
