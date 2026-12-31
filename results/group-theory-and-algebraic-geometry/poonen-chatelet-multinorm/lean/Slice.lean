import Fibers

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Polynomial
namespace Chatelet
universe u
variable {K:Type u} [Field K]

/-- Precisely the nonzero product of the three quadratic norm groups.
For nonsquare d, NormValue d is the usual norm from K(√d), by the
standard formula N(y+√d z)=y²−dz². -/
def Multinorm (a b c:K):Prop :=
  ∃ r s t:K,r≠0 ∧ s≠0 ∧ t≠0 ∧ NormValue a r ∧ NormValue b s ∧
    NormValue (a*b) t ∧ r*s*t=c

lemma multinorm_single {a b c:K} (hc:c≠0) (hn:NormValue a c):
    Multinorm a b c:=⟨c,1,1,hc,one_ne_zero,one_ne_zero,hn,norm_one b,norm_one (a*b),by ring⟩

/-- Actual finite-chart rational map into the multinorm torsor on the
nondegenerate locus. The last two coordinates are the norms of the
inverses of x+√b and x+√(ab). No division by zero is allowed. -/
theorem finite_to_multinorm {a b c:K} (hi:IndependentClasses a b) (hc:c≠0)
    (x:K) (V:FiberVec a ((slicePoly a b c).eval x)):Multinorm a b c:=by
  let d:=x^2-b
  let e:=x^2-a*b
  have hd:d≠0:=by
    intro h
    exact hi.2.2.2.1 ⟨x,sub_eq_zero.mp h⟩
  have he:e≠0:=by
    intro h
    exact hi.2.2.2.2 ⟨x,sub_eq_zero.mp h⟩
  have hN:NormValue a (c*(d*e)):=by
    simpa [slice_eval,d,e] using fiber_norm V hi.2.2.1
  have hD:NormValue b d:=⟨x,1,by simp [qnorm,d]⟩
  have hE:NormValue (a*b) e:=⟨x,1,by simp [qnorm,e]⟩
  refine ⟨c*(d*e),d⁻¹,e⁻¹,mul_ne_zero hc (mul_ne_zero hd he),
    inv_ne_zero hd,inv_ne_zero he,hN,norm_inv hD hd,norm_inv hE he,?_⟩
  field_simp [hd,he]

/-- At infinity, the quartic leading coefficient is c; the projective
fiber cannot have W=0 when a is nonsquare. -/
theorem infinity_to_multinorm {a b c:K} (hi:IndependentClasses a b) (hc:c≠0)
    (V:FiberVec a (slicePoly a b c).leadingCoeff):Multinorm a b c:=by
  apply multinorm_single hc
  simpa [slice_leading] using fiber_norm V hi.2.2.1

/-- Global points do not exist even after adding every projective fibre
    over the whole base P¹; the argument covers degenerate/infinite
    fibres and all homogeneous coordinates. -/
theorem global_empty [NumberField K] (H:HilbertFacts K) {a b c:K}
    (hi:IndependentClasses a b) (hcyc:CyclicEverywhere a b) (hc:c≠0)
    (hphi:phi H a b c=1):IsEmpty (SurfacePoints a (slicePoly a b c)):=by
  refine ⟨fun P=>?_⟩
  have hm:Multinorm a b c:=by
    obtain ⟨x,V⟩:=P
    cases x with
    | none => exact infinity_to_multinorm hi hc (repr V)
    | some x => exact finite_to_multinorm hi hc x (repr V)
  obtain ⟨r,s,t,hr,hs,ht,nr,ns,nt,he⟩:=hm
  have hz:=phi_three_norms H hi.1 hi.2.1 hcyc hr hs ht nr ns nt
  rw [he,hphi] at hz
  exact one_ne_zero hz

/-- At any split place the corresponding point is already a point of
    the smooth model, no finite-field point counts. -/
theorem local_slice_point [CharZero K] {a b c:K} (ha:a≠0)
    (hs:Square a ∨ Square b ∨ Square (a*b)):
    Nonempty (SurfacePoints a (slicePoly a b c)):=by
  rcases hs with ha'|hb'|hab'
  · obtain ⟨y,z,hy⟩:=norm_square (t:=c) ha ha'
    have hz:qnorm a y z=(slicePoly a b c).leadingCoeff:=by simpa [slice_leading] using hy
    exact ⟨infinityPoint (P:=slicePoly a b c) (affineRep hz)⟩
  · obtain ⟨x,hx⟩:=hb'
    have h:qnorm a 0 0=(slicePoly a b c).eval x:=by simp [qnorm,slice_eval,hx]
    exact ⟨finitePoint (P:=slicePoly a b c) x (affineRep h)⟩
  · obtain ⟨x,hx⟩:=hab'
    have h:qnorm a 0 0=(slicePoly a b c).eval x:=by simp [qnorm,slice_eval,hx]
    exact ⟨finitePoint (P:=slicePoly a b c) x (affineRep h)⟩

/-- A nonsplit binary norm still has a point at the vertex of one of
its two degenerate conics, whose total-space base derivative is
nonzero. This is valid for every base-changed field. -/
theorem vertex_when_nonsplit [CharZero K] {a b c:K}
    (hP:(slicePoly a b c).Separable) (hs:Square b ∨ Square (a*b)):
    ∃ x:K,(slicePoly a b c).eval x=0 ∧
      qnorm a 0 0=(slicePoly a b c).eval x ∧
      -(derivative (slicePoly a b c)).eval x≠0:=by
  obtain ⟨x,hx⟩|⟨x,hx⟩:=hs
  · have hroot:(slicePoly a b c).eval x=0:=by simp [slice_eval,hx]
    exact ⟨x,hroot,by simp [hroot,qnorm],smooth_vertex hP hroot⟩
  · have hroot:(slicePoly a b c).eval x=0:=by simp [slice_eval,hx]
    exact ⟨x,hroot,by simp [hroot,qnorm],smooth_vertex hP hroot⟩

/-- At EVERY genuine completion of K, including all real/complex and
    nonarchimedean ones, exhibit a projective point of the same model. -/
theorem everywhere_local [CharZero K] {a b c:K} (ha:a≠0)
    (hcyc:CyclicEverywhere a b):
    ∀ v:Place K,Nonempty (SurfacePoints (localMap v a) ((slicePoly a b c).map (localMap v))) :=by
  intro v
  rw [slice_map]
  have hs:Square (localMap v a) ∨ Square (localMap v b) ∨
      Square (localMap v a*localMap v b):=by
    simpa only [SplitAt,map_mul] using hcyc v
  exact local_slice_point ((map_ne_zero (localMap v)).2 ha) hs

/-- Additionally at nonsplit local places, the particular vertex used
    by the proof really is a simple-root point even after base change. -/
theorem local_vertex [CharZero K] {a b c:K} (hi:IndependentClasses a b) (hc:c≠0)
    (hcyc:CyclicEverywhere a b) (v:Place K) (hn:¬SplitAt a v):
    ∃ x:Completion v,
      ((slicePoly a b c).map (localMap v)).eval x=0 ∧
      qnorm (localMap v a) 0 0=((slicePoly a b c).map (localMap v)).eval x ∧
      -((slicePoly a b c).map (localMap v)).derivative.eval x≠0:=by
  have hsep : ((slicePoly a b c).map (localMap v)).Separable := (slice_sep hi hc).map
  rw [slice_map] at hsep ⊢
  have hs:Square (localMap v b) ∨ Square (localMap v a*localMap v b):=by
    simpa only [SplitAt,map_mul] using (hcyc v).resolve_left hn
  exact vertex_when_nonsplit hsep hs

/-- A Châtelet equation and all of its projective bundle points, as
defined by Poonen §5. The actual places and their completions are fixed
by Places, not an arbitrarily selected test family. -/
def HasseFailure (D:ChateletData K):Prop :=
  IsEmpty (SurfacePoints D.a D.P) ∧
  ∀ v:Place K,Nonempty (SurfacePoints (localMap v D.a) (D.P.map (localMap v)))

/-- The complete constructive multinorm-to-Châtelet transfer, for any
admissible a,b and prescribed c with nontrivial character. -/
theorem transfer [NumberField K] (H:HilbertFacts K) {a b c:K}
    (hi:IndependentClasses a b) (hcyc:CyclicEverywhere a b) (hc:c≠0)
    (hphi:phi H a b c=1):HasseFailure (sliceData hi hc):=
  ⟨global_empty H hi hcyc hc hphi,everywhere_local hi.1 hcyc⟩

/-- Exact all-number-field result, using the explicitly typed known
    class-field-theoretic inputs only. -/
theorem poonen_data [NumberField K] (B:BiquadraticFacts K) (H:HilbertFacts K):
    ∃ D:ChateletData K,HasseFailure D:=by
  obtain ⟨a,b,hi,hcyc⟩:=B.cyclic
  obtain ⟨c,hc,hphi⟩:=obstruction H B hi
  exact ⟨sliceData hi hc,transfer H hi hcyc hc hphi⟩

#print axioms finite_to_multinorm
#print axioms infinity_to_multinorm
#print axioms global_empty
#print axioms everywhere_local
#print axioms local_vertex
#print axioms transfer
#print axioms poonen_data
end Chatelet
