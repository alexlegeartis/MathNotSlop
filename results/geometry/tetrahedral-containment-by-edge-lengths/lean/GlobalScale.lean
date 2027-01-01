module
public import Reflection
public import Congruence
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

theorem support_mirror (P Q : Tet) (R : M) (i : Fin 4) :
    support P (mirror Q) R i=support P Q (-R) i := by
  simp [support,mirror_vertex,Matrix.mulVec_neg,Matrix.neg_mulVec]
theorem energy_mirror (P Q : Tet) (R : M) : energy P (mirror Q) R=energy P Q (-R) := by
  simp [energy,support_mirror]
theorem exposed_mirror (P Q : Tet) (R : M) :
    Exposed P (mirror Q) R ↔ Exposed P Q (-R) := by
  simp [Exposed,support_mirror,mirror_vertex,Matrix.mulVec_neg,Matrix.neg_mulVec]
theorem scale_mirror (Q : Tet) (r : ℝ) (hr : 0<r) :
    scaleTet (mirror Q) r hr=mirror (scaleTet Q r hr) := by
  cases Q with
  | mk B h => simp [scaleTet,mirror,smul_neg]

/-- At the global maximal positive similarity scale, allowing both
components of O(3), a placement touches all four facets and has a
source edge contained in a host facet. -/
theorem optimal_scale (P Q : Tet) :
    ∃ (R : M) (r : ℝ) (hr : 0<r) (t : V),
      Ortho R ∧ r=1/energy P Q R ∧ setFit P (scaleTet Q r hr) R t ∧
      (∀ i,support P (scaleTet Q r hr) R i+dot (P.normal i) t=bound i) ∧
      Exposed P (scaleTet Q r hr) R ∧
      ∀ (s : ℝ) (hs : 0<s) (S : M) (v : V),
      Ortho S → setFit P (scaleTet Q s hs) S v → s≤r := by
  obtain ⟨R,r,hr,t,hR,he,hfit,hall,hx,hopt⟩ := optimal_proper_scale P Q
  obtain ⟨R',r',hr',t',hR',he',hfit',hall',hx',hopt'⟩ := optimal_proper_scale P (mirror Q)
  rw [scale_mirror,mirror_fit] at hfit'
  rw [scale_mirror] at hall' hx'
  simp_rw [support_mirror] at hall'
  rw [exposed_mirror] at hx'
  rw [energy_mirror] at he'
  have hb (s : ℝ) (hs : 0<s) (S : M) (v : V) (hS : Ortho S)
      (h : setFit P (scaleTet Q s hs) S v) : s≤r ∨ s≤r' := by
    rcases ortho_det hS with hd|hd
    · exact Or.inl (hopt s hs S v ⟨hS,hd⟩ h)
    · apply Or.inr
      apply hopt' s hs (-S) v (neg_proper hS hd)
      rwa [scale_mirror,mirror_fit,neg_neg]
  by_cases hrr : r'≤r
  · exact ⟨R,r,hr,t,hR.1,he,hfit,hall,hx,
      fun s hs S v hS hv=>(hb s hs S v hS hv).elim id (fun h=>h.trans hrr)⟩
  · have hrr' : r≤r' := le_of_lt (lt_of_not_ge hrr)
    exact ⟨-R',r',hr',t',neg_ortho hR'.1,he',hfit',hall',hx',
      fun s hs S v hS hv=>(hb s hs S v hS hv).elim (fun h=>h.trans hrr') id⟩

#print axioms TetraGeom.optimal_scale
end TetraGeom
