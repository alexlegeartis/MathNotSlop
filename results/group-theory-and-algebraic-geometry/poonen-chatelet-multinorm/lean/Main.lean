import Elementary

set_option autoImplicit false
noncomputable section
open Polynomial
namespace Chatelet
universe u v
variable {K:Type u} [Field K] [NumberField K]

/-- Exact result for every number field, with actual quartic and
every completion. Only the previously established global-field
inputs are supplied as typed hypotheses. -/
theorem verified_poonen (B:BiquadraticFacts K) (H:HilbertFacts K):
    ∃ D:ChateletData K,HasseFailure D:=
  poonen_data B H

/-- Explicit form of the same construction in homogeneous coordinates.
It includes the degree, separability, actual all-place projective
point statement and the scalar character witness. -/
theorem verified_homogeneous (B:BiquadraticFacts K) (H:HilbertFacts K):
    ∃ a b c:K,IndependentClasses a b ∧ CyclicEverywhere a b ∧ c≠0 ∧
      phi H a b c=1 ∧ (slicePoly a b c).natDegree=4 ∧
      (slicePoly a b c).Separable ∧ (reversePoly a b c).Separable ∧
      IsEmpty (WeightedPoints a b c) ∧
      ∀ v:Place K,Nonempty (WeightedPoints (localMap v a) (localMap v b) (localMap v c)):=by
  obtain ⟨a,b,hi,hy⟩:=B.cyclic
  obtain ⟨c,hc,hphi⟩:=obstruction H B hi
  exact ⟨a,b,c,hi,hy,hc,hphi,slice_deg a b hc,slice_sep hi hc,reverse_sep hi hc,
    weighted_transfer H hi hy hc hphi⟩

/-- Full smooth projective geometrically integral interpretation,
using only Poonen's known generic conic-bundle construction and
properness to interpret the checked explicit mathematical data. -/
theorem verified_geometric (B:BiquadraticFacts K) (H:HilbertFacts K)
    (G:VarietySemantics.{u,v} K) (T:GeneralGeometry K G):
    ∃ D:ChateletData K,∃ S:G.Variety,
      G.modelOf S D ∧ G.smooth S ∧ G.projective S ∧ G.geometricallyIntegral S ∧
      IsEmpty (G.points K (RingHom.id K) S) ∧ Nonempty (G.adelicPoints S) ∧
      ∀ v:Place K,Nonempty (G.points (Completion v) (localMap v) S):=
  poonen_geometric B H G T

/-- Chebotarev is used independently of the existence of a
biquadratic field. This makes the second prime construction an
actual alternative to the Shafarevich/Frei–Loughran–Newton existence
theorem, rather than relying on that theorem a second time. -/
def ChebotarevFlags (K:Type u) [Field K] : Prop :=
  ∀ a b:K,IndependentClasses a b→∀ εa εb:Bool,∃ v:Place K,
    isFinite v ∧ (SplitAt a v ↔ εa=true) ∧ (SplitAt b v ↔ εb=true)

theorem verified_elementary (D:DirichletOne) (R:RationalLocalFacts) (E:ElementaryFieldFacts K)
    (C:ChebotarevFlags K) (H:HilbertFacts K):
    ∃ A:ChateletData K,HasseFailure A:=by
  obtain ⟨p,q,_,_,_,_,_,_,_,hi,hy⟩:=elementary_construction D R E
  exact poonen_data ⟨⟨p,q,hi,hy⟩,C⟩ H

#print axioms verified_poonen
#print axioms verified_homogeneous
#print axioms verified_geometric
#print axioms verified_elementary
#print axioms rational_example
#print axioms rational_polynomial
#print axioms phi_three_norms
#print axioms obstruction
#print axioms elementary_construction
#print axioms chart_gradient
#print axioms local_vertex
#print axioms weighted_points_iff
end Chatelet
