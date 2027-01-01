import Companion

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

/-- Literal marked process theorem: all Borel count distributions at every
    order q≤p match the strictly stationary reference, with actual simple,
    homogeneous Poisson marginals and infinite divisibility. -/
theorem milne_marked (C:ClusterInput) (F:FddInput) (p:ℕ) (hp:0<p) :
    ∃ P Q:Process (2^p),
      ClusterResult pert id (fun _=>1) P ∧ ClusterResult base id (fun _=>1) Q ∧
      PointLaw P ∧ PointLaw Q ∧ FiniteIntensity P ∧ FiniteIntensity Q ∧
      InfiniteDiv P ∧ InfiniteDiv Q ∧ SimpleLaw P ∧ SimpleLaw Q ∧
      HomogeneousMarginals P ∧ HomogeneousMarginals Q ∧
      (∀ q:ℕ,q≤p→EqualOrder q P Q) ∧ StrictStationary Q ∧
      Stationary p P ∧ ¬Stationary (p+1) P := by
  obtain ⟨P,Q,HP,HQ,E,SQ,SP,Hfail⟩:=marked_separation C F p
  obtain ⟨hP,hQ⟩:=marked_homogeneous p hp HP HQ E
  exact ⟨P,Q,HP,HQ,HP.point,HQ.point,HP.finite,HQ.finite,HP.div,HQ.div,
    HP.simple (fun _=>rfl),HQ.simple (fun _=>rfl),hP,hQ,
    fun _ hq=>lower_equal hq E,SQ,SP,Hfail⟩

/-- For every positive integer number of marks. Multiplicities are allowed,
    with actual weighted one-mark projection and independent Poisson append. -/
theorem milne_every_mark_count (C:ClusterInput) (F:FddInput) (AP:AppendInput)
    (p m:ℕ) (hp:0<p) (hm:0<m) :
    ∃ P Q:Process m,PointLaw P ∧ PointLaw Q ∧ FiniteIntensity P ∧
      FiniteIntensity Q ∧ InfiniteDiv P ∧ InfiniteDiv Q ∧
      (∀ q:ℕ,q≤p→EqualOrder q P Q) ∧ StrictStationary Q ∧
      Stationary p P ∧ ¬Stationary (p+1) P := by
  cases m with
  | zero=>omega
  | succ n=>
    obtain ⟨P,Q,hP,hQ,pF,qF,pD,qD,E,SQ,SP,B⟩:=fixed_marks C F AP p n
    exact ⟨P,Q,hP,hQ,pF,qF,pD,qD,fun _ hq=>lower_equal hq E,SQ,SP,B⟩

/-- The companion is about simplicity on R×Fin m, even allowing different
    marks at one time: m-set stationarity already forces strict stationarity. -/
theorem milne_simple_cap (A:AvoidanceInput) {m:ℕ} (P:Process m)
    (hP:PointLaw P) (hS:MarkSimpleLaw P) : Stationary m P→StrictStationary P :=
  marked_order_cap A hP hS

#print axioms encode_surj
#print axioms encode_code
#print axioms det_power_sub_one
#print axioms h_abs
#print axioms pert_bound
#print axioms int_h_prod
#print axioms cancel_p
#print axioms moment_witness
#print axioms witness_nonzero
#print axioms moment_translated_zero
#print axioms finite_touch
#print axioms exponent_delta
#print axioms exponent_base_shift
#print axioms cluster_meas
#print axioms reference_strict
#print axioms equality_p
#print axioms failure_next
#print axioms marked_separation
#print axioms scalar_separation
#print axioms haar_projection_verified
#print axioms marked_homogeneous
#print axioms jointLaw_append
#print axioms appended_law_iff
#print axioms fixed_marks
#print axioms lower_equal
#print axioms marked_order_cap
#print axioms milne_marked
#print axioms milne_every_mark_count
#print axioms milne_simple_cap

end
end MFC
