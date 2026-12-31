import Slice

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial
namespace Chatelet
universe u
variable {K:Type u} [Field K]

/-- The exact homogeneous degree-four section on the projective line. -/
def sectionForm (a b x t:K):K:=(x^2-b*t^2)*(x^2-a*b*t^2)
lemma sectionForm_scale (a b x t l:K):
    sectionForm a b (l*x) (l*t)=l^4*sectionForm a b x t:=by unfold sectionForm; ring
lemma sectionForm_finite (a b c x:K):
    c*sectionForm a b x 1=(slicePoly a b c).eval x:=by rw [slice_eval]; simp [sectionForm]
lemma sectionForm_infinite (a b c:K):
    c*sectionForm a b 1 0=(slicePoly a b c).leadingCoeff:=by rw [slice_leading]; simp [sectionForm]

/-- Complete homogeneous coordinates in the projective bundle:
base [X:T], fibre [Y:Z:W] with Y,Z of degree two over the base.
This represents the globally defined equation, not just the affine
chart. Both nonzero conditions are exact. -/
structure WeightedVec (a b c:K) where
  x : K
  t : K
  y : K
  z : K
  w : K
  base_nonzero : x≠0 ∨ t≠0
  fibre_nonzero : y≠0 ∨ z≠0 ∨ w≠0
  equation : qnorm a y z=c*sectionForm a b x t*w^2

/-- Base scaling λ and fibre scaling μ act by weights (1,1;2,2,0). -/
def WeightedRel {a b c:K} (P Q:WeightedVec a b c):Prop :=
  ∃ l m:K,l≠0 ∧ m≠0 ∧
    Q.x=l*P.x ∧ Q.t=l*P.t ∧
    Q.y=(l^2*m)*P.y ∧ Q.z=(l^2*m)*P.z ∧ Q.w=m*P.w

lemma weightedRel_refl {a b c:K} (P:WeightedVec a b c):WeightedRel P P:=by
  refine ⟨1,1,one_ne_zero,one_ne_zero,?_,?_,?_,?_,?_⟩ <;> simp
lemma weightedRel_symm {a b c:K} {P Q:WeightedVec a b c} (h:WeightedRel P Q):
    WeightedRel Q P:=by
  obtain ⟨l,m,hl,hm,hx,ht,hy,hz,hw⟩:=h
  refine ⟨l⁻¹,m⁻¹,inv_ne_zero hl,inv_ne_zero hm,?_,?_,?_,?_,?_⟩
  · rw [hx]; field_simp [hl]
  · rw [ht]; field_simp [hl]
  · rw [hy]; field_simp [hl,hm]
  · rw [hz]; field_simp [hl,hm]
  · rw [hw]; field_simp [hm]
lemma weightedRel_trans {a b c:K} {P Q R:WeightedVec a b c}
    (h₁:WeightedRel P Q) (h₂:WeightedRel Q R):WeightedRel P R:=by
  obtain ⟨l,m,hl,hm,hx,ht,hy,hz,hw⟩:=h₁
  obtain ⟨l',m',hl',hm',hx',ht',hy',hz',hw'⟩:=h₂
  refine ⟨l'*l,m'*m,mul_ne_zero hl' hl,mul_ne_zero hm' hm,?_,?_,?_,?_,?_⟩
  · rw [hx',hx]; ring
  · rw [ht',ht]; ring
  · rw [hy',hy]; ring
  · rw [hz',hz]; ring
  · rw [hw',hw]; ring

def weightedSetoid (a b c:K):Setoid (WeightedVec a b c) where
  r:=WeightedRel
  iseqv:=⟨weightedRel_refl,weightedRel_symm,weightedRel_trans⟩

def WeightedPoints (a b c:K):Type u:=Quotient (weightedSetoid a b c)

/-- Explicit representative normalization with T nonzero. -/
def normalizeFinite {a b c:K} (P:WeightedVec a b c) (ht:P.t≠0):
    FiberVec a ((slicePoly a b c).eval (P.x/P.t)) where
  y:=P.y/P.t^2
  z:=P.z/P.t^2
  w:=P.w
  nonzero:=by
    rcases P.fibre_nonzero with h|h|h
    · exact Or.inl (div_ne_zero h (pow_ne_zero 2 ht))
    · exact Or.inr (Or.inl (div_ne_zero h (pow_ne_zero 2 ht)))
    · exact Or.inr (Or.inr h)
  equation:=by
    rw [slice_eval]
    have he:=P.equation
    unfold qnorm sectionForm at he
    unfold qnorm
    field_simp [ht]
    linear_combination he

/-- Explicit representative normalization at the projective point ∞. -/
def normalizeInfinity {a b c:K} (P:WeightedVec a b c) (ht:P.t=0):
    FiberVec a (slicePoly a b c).leadingCoeff where
  y:=P.y/P.x^2
  z:=P.z/P.x^2
  w:=P.w
  nonzero:=by
    have hx:=P.base_nonzero.resolve_right (not_not_intro ht)
    rcases P.fibre_nonzero with h|h|h
    · exact Or.inl (div_ne_zero h (pow_ne_zero 2 hx))
    · exact Or.inr (Or.inl (div_ne_zero h (pow_ne_zero 2 hx)))
    · exact Or.inr (Or.inr h)
  equation:=by
    have hx:=P.base_nonzero.resolve_right (not_not_intro ht)
    rw [slice_leading]
    have he:=P.equation
    unfold qnorm sectionForm at he
    rw [ht] at he
    simp at he
    unfold qnorm
    field_simp [hx]
    linear_combination he

/-- Every homogeneous point is accounted for by the normalized
finite/infinity charts, including all projective fibres. -/
def normalizedPoint {a b c:K} (P:WeightedVec a b c):SurfacePoints a (slicePoly a b c):=by
  classical
  by_cases ht:P.t=0
  · exact infinityPoint (normalizeInfinity P ht)
  · exact finitePoint (P.x/P.t) (normalizeFinite P ht)

def fromFinite {a b c:K} (x:K) (V:FiberVec a ((slicePoly a b c).eval x)):
    WeightedVec a b c :=
  ⟨x,1,V.y,V.z,V.w,Or.inr one_ne_zero,V.nonzero,by rw [sectionForm_finite]; exact V.equation⟩
def fromInfinity {a b c:K} (V:FiberVec a (slicePoly a b c).leadingCoeff):
    WeightedVec a b c :=
  ⟨1,0,V.y,V.z,V.w,Or.inl one_ne_zero,V.nonzero,by rw [sectionForm_infinite]; exact V.equation⟩

def fromNormalized {a b c:K} (P:SurfacePoints a (slicePoly a b c)):WeightedVec a b c:=by
  obtain ⟨x,V⟩:=P
  cases x with
  | none => exact fromInfinity (repr V)
  | some x => exact fromFinite x (repr V)

/-- The full weighted homogeneous projective model and the complete
chart model have exactly equivalent rational-point existence.
This suffices for the Hasse statement in either representation. -/
theorem weighted_points_iff (a b c:K):
    Nonempty (WeightedPoints a b c) ↔ Nonempty (SurfacePoints a (slicePoly a b c)):=by
  constructor
  · rintro ⟨P⟩; exact ⟨normalizedPoint (Quotient.out P)⟩
  · rintro ⟨P⟩; exact ⟨Quotient.mk _ (fromNormalized P)⟩

/-- The global projective equation in homogeneous coordinates, over
the exact base K, is insoluble. Every actual completion has a point of
that same homogeneous equation. -/
theorem weighted_transfer [NumberField K] (H:HilbertFacts K) {a b c:K}
    (hi:IndependentClasses a b) (hcyc:CyclicEverywhere a b) (hc:c≠0)
    (hphi:phi H a b c=1):
    IsEmpty (WeightedPoints a b c) ∧
    ∀ v:Place K,Nonempty (WeightedPoints (localMap v a) (localMap v b) (localMap v c)):=by
  constructor
  · exact ⟨fun P=>(global_empty H hi hcyc hc hphi).false
      (Classical.choice ((weighted_points_iff a b c).mp ⟨P⟩))⟩
  · intro v
    have hL:=everywhere_local (c:=c) hi.1 hcyc v
    rw [slice_map] at hL
    exact (weighted_points_iff (localMap v a) (localMap v b) (localMap v c)).mpr hL

#print axioms weighted_points_iff
#print axioms weighted_transfer
end Chatelet
