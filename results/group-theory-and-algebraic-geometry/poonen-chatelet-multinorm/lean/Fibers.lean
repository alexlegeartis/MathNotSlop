import Quartic

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Polynomial
namespace Chatelet
universe u
variable {K:Type u} [Field K]

/-- A representative of a projective point of the diagonal conic
    Y²−aZ²=qW². No coordinate chart is omitted. -/
structure FiberVec (a q:K) where
  y : K
  z : K
  w : K
  nonzero : y≠0 ∨ z≠0 ∨ w≠0
  equation : qnorm a y z=q*w^2

def FiberRel {a q:K} (P Q:FiberVec a q):Prop :=
  ∃ s:K,s≠0 ∧ Q.y=s*P.y ∧ Q.z=s*P.z ∧ Q.w=s*P.w

def fiberSetoid (a q:K):Setoid (FiberVec a q) where
  r:=FiberRel
  iseqv:=by
    refine ⟨?_,?_,?_⟩
    · intro P; exact ⟨1,one_ne_zero,by simp,by simp,by simp⟩
    · intro P Q h
      obtain ⟨s,hs,hy,hz,hw⟩:=h
      refine ⟨s⁻¹,inv_ne_zero hs,?_,?_,?_⟩ <;>
        [rw [hy];rw [hz];rw [hw]] <;> rw [←mul_assoc,inv_mul_cancel₀ hs,one_mul]
    · intro P Q R h₁ h₂
      obtain ⟨s,hs,hy,hz,hw⟩:=h₁
      obtain ⟨t,ht,hy',hz',hw'⟩:=h₂
      refine ⟨t*s,mul_ne_zero ht hs,?_,?_,?_⟩
      · rw [hy',hy,mul_assoc]
      · rw [hz',hz,mul_assoc]
      · rw [hw',hw,mul_assoc]

/-- Actual homogeneous coordinates modulo common nonzero scaling. -/
def ProjectiveFiber (a q:K):Type u:=Quotient (fiberSetoid a q)

def proj {a q:K} (P:FiberVec a q):ProjectiveFiber a q:=Quotient.mk _ P
def repr {a q:K} (P:ProjectiveFiber a q):FiberVec a q:=Quotient.out P

lemma proj_repr {a q:K} (P:ProjectiveFiber a q):proj (repr P)=P:=Quotient.out_eq P

lemma nonempty_fiber_iff {a q:K}:Nonempty (ProjectiveFiber a q) ↔ Nonempty (FiberVec a q):=
  ⟨fun ⟨P⟩=>⟨repr P⟩,fun ⟨P⟩=>⟨proj P⟩⟩

lemma fiberVecW {a q:K} (ha:¬Square a) (P:FiberVec a q):P.w≠0:=by
  intro hw
  have hh:qnorm a P.y P.z=0:=by rw [P.equation,hw]; ring
  have hyz:=norm_zero_nonsquare ha hh
  exact P.nonzero.elim (fun h=>h hyz.1) (fun h=>h.elim (fun h'=>h' hyz.2) (fun h'=>h' hw))

/-- A point on a conic with nonsquare a yields the actual affine norm
    equation after dividing both numerator coordinates by W. -/
lemma fiber_norm {a q:K} (P:FiberVec a q) (ha:¬Square a):NormValue a q:=by
  have hw:=fiberVecW ha P
  refine ⟨P.y/P.w,P.z/P.w,?_⟩
  have he:=P.equation
  unfold qnorm at he ⊢
  field_simp [hw]
  linear_combination he

def affineRep {a q:K} {y z:K} (h:qnorm a y z=q):FiberVec a q :=
  ⟨y,z,1,Or.inr (Or.inr one_ne_zero),by simpa using h⟩

/-- A nonzero change of fibre scale by (Y,Z,W)↦(sY,sZ,W), with new
    coefficient q'=s²q, precisely the transition of the O(2) bundle. -/
def fiberChangeVec {a q q' s:K} (hs:s≠0) (hq:q'=s^2*q) (P:FiberVec a q):
    FiberVec a q' where
  y:=s*P.y
  z:=s*P.z
  w:=P.w
  nonzero:=by
    rcases P.nonzero with h|h|h
    · exact Or.inl (mul_ne_zero hs h)
    · exact Or.inr (Or.inl (mul_ne_zero hs h))
    · exact Or.inr (Or.inr h)
  equation:=by
    rw [hq]
    calc
      qnorm a (s*P.y) (s*P.z)=s^2*qnorm a P.y P.z:=by unfold qnorm; ring
      _=s^2*q*P.w^2:=by rw [P.equation]; ring

lemma fiberChange_rel {a q q' s:K} (hs:s≠0) (hq:q'=s^2*q) {P Q:FiberVec a q}
    (h:FiberRel P Q):FiberRel (fiberChangeVec hs hq P) (fiberChangeVec hs hq Q):=by
  obtain ⟨t,ht,hy,hz,hw⟩:=h
  exact ⟨t,ht,by simp [fiberChangeVec,hy]; ring,by simp [fiberChangeVec,hz]; ring,hw⟩

def fiberChange {a q q' s:K} (hs:s≠0) (hq:q'=s^2*q):
    ProjectiveFiber a q→ProjectiveFiber a q':=
  Quotient.map (fiberChangeVec hs hq) (fun _ _ h=>fiberChange_rel hs hq h)

lemma fiberChange_proj {a q q' s:K} (hs:s≠0) (hq:q'=s^2*q) (P:FiberVec a q):
    fiberChange hs hq (proj P)=proj (fiberChangeVec hs hq P):=rfl

lemma inverse_coeff {q q' s:K} (hs:s≠0) (hq:q'=s^2*q):q=(s⁻¹)^2*q':=by
  rw [hq]
  field_simp [hs]

/-- The change of coordinates is an equivalence, not only an affine
    point injection; degenerate fibres are included. -/
def fiberEquiv {a q q' s:K} (hs:s≠0) (hq:q'=s^2*q):
    ProjectiveFiber a q ≃ ProjectiveFiber a q' where
  toFun:=fiberChange hs hq
  invFun:=fiberChange (inv_ne_zero hs) (inverse_coeff hs hq)
  left_inv:=by
    intro P
    refine Quotient.inductionOn P ?_
    intro V
    apply Quotient.sound
    refine ⟨1,one_ne_zero,?_,?_,?_⟩
    · change V.y=1*(s⁻¹*(s*V.y)); rw [one_mul,←mul_assoc,inv_mul_cancel₀ hs,one_mul]
    · change V.z=1*(s⁻¹*(s*V.z)); rw [one_mul,←mul_assoc,inv_mul_cancel₀ hs,one_mul]
    · change V.w=1*V.w; simp
  right_inv:=by
    intro P
    refine Quotient.inductionOn P ?_
    intro V
    apply Quotient.sound
    refine ⟨1,one_ne_zero,?_,?_,?_⟩
    · change V.y=1*(s*(s⁻¹*V.y)); rw [one_mul,←mul_assoc,mul_inv_cancel₀ hs,one_mul]
    · change V.z=1*(s*(s⁻¹*V.z)); rw [one_mul,←mul_assoc,mul_inv_cancel₀ hs,one_mul]
    · change V.w=1*V.w; simp

/-- The exact transition, over the common affine open x≠0, for the
two projective conic-bundle charts:
u=x⁻¹, Y'=x⁻²Y, Z'=x⁻²Z, W'=W. -/
def sliceOverlap (a b c:K) {x:K} (hx:x≠0):
    ProjectiveFiber a ((slicePoly a b c).eval x) ≃
    ProjectiveFiber a ((reversePoly a b c).eval x⁻¹):=
  fiberEquiv (s:=(x⁻¹)^2) (pow_ne_zero 2 (inv_ne_zero hx))
    (by rw [overlap_eval a b c hx]; ring)

def fiberCoefficient (P:K[X]) : Option K→K
  | some x=>P.eval x
  | none=>P.leadingCoeff

/-- Full point set of Poonen's standard projective conic bundle, using
    the affine open of P¹ plus its point at infinity. Quotient fibres
    are all projective, even when degenerate. -/
def SurfacePoints (a:K) (P:K[X]):Type u:=
  Σ x:Option K,ProjectiveFiber a (fiberCoefficient P x)

def finitePoint {a:K} {P:K[X]} (x:K) (V:FiberVec a (P.eval x)):SurfacePoints a P:=
  ⟨some x,proj V⟩
def infinityPoint {a:K} {P:K[X]} (V:FiberVec a P.leadingCoeff):SurfacePoints a P:=
  ⟨none,proj V⟩

/-- The original section is the finite chart and the reciprocal section
    takes value equal to the leading coefficient at infinity. -/
def infinityChartEquiv (a b c:K):
    ProjectiveFiber a ((slicePoly a b c).leadingCoeff) ≃
    ProjectiveFiber a ((reversePoly a b c).eval 0):=by
  rw [slice_leading,reverse_at_zero]

/-- Explicit degree-four Châtelet model data as defined in Poonen
    (2009), §5: nonzero binary-norm coefficient, separable quartic. -/
structure ChateletData (K:Type u) [Field K] where
  a : K
  P : K[X]
  a_nonzero : a≠0
  degree_four : P.natDegree=4
  separable : P.Separable

def sliceData [CharZero K] {a b c:K} (hi:IndependentClasses a b) (hc:c≠0):ChateletData K :=
  ⟨a,slicePoly a b c,hi.1,slice_deg a b hc,slice_sep hi hc⟩

/-- The gradient of Y²−aZ²−P(x)W² has a nonzero coordinate at
    every projective representative, for a separable polynomial.
    In particular, the singular point of the fibre over a root is
    smooth in the total space because ∂/∂x is nonzero. -/
theorem chart_gradient [CharZero K] {a:K} (ha:a≠0) {P:K[X]} (hP:P.Separable)
    {x:K} (V:FiberVec a (P.eval x)):
    2*V.y≠0 ∨ -(2*a*V.z)≠0 ∨ -(2*P.eval x*V.w)≠0 ∨
      -(P.derivative.eval x*V.w^2)≠0:=by
  by_cases hy:V.y=0
  · by_cases hz:V.z=0
    · have hw:V.w≠0:=by rcases V.nonzero with h|h|h; exact False.elim (h hy); exact False.elim (h hz); exact h
      have hroot:P.eval x=0:=by
        have he:=V.equation
        rw [hy,hz] at he
        simp [qnorm] at he
        exact he.resolve_right hw
      exact Or.inr (Or.inr (Or.inr (neg_ne_zero.mpr
        (mul_ne_zero (separable_root_simple hP hroot) (pow_ne_zero 2 hw)))))
    · exact Or.inr (Or.inl (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num: (2:K)≠0) ha) hz)))
  · exact Or.inl (mul_ne_zero (by norm_num:(2:K)≠0) hy)

theorem smooth_vertex [CharZero K] {P:K[X]} (hP:P.Separable) {x:K} (hx:P.eval x=0):
    -(P.derivative.eval x)≠0:=neg_ne_zero.mpr (separable_root_simple hP hx)

#print axioms fiber_norm
#print axioms fiberEquiv
#print axioms sliceOverlap
#print axioms chart_gradient
end Chatelet
