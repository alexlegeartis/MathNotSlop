import Sharp
import PStationary
import Signed
open Real Set
open scoped Classical
namespace Seiffert
noncomputable section

def average (r x y:ℝ) : ℝ := (arith x y+pairPower r x y)/2

theorem average_norm {x y:ℝ} (hx:0<x) (hy:0<y) (hne:x≠y) (r:ℝ) :
    average r x y=arith x y*((1+M r (ratio x y))/2) := by
  rw [average,pairPower_norm hx hy hne]; ring

theorem secondSeiffert_iff {r:ℝ} (hr:1<r) :
    (∀ x y:ℝ,0<x→0<y→x≠y→pairT x y<average r x y) ↔ rT≤r := by
  rw [←T_iff hr,←pair_iff T (fun t=>(1+M r t)/2)]
  constructor <;> intro H x y hx hy hne
  · have H' := H x y hx hy hne
    rw [(pair_norm hx hy hne).1,average_norm hx hy hne] at H'
    exact H'
  · rw [(pair_norm hx hy hne).1,average_norm hx hy hne]
    exact H x y hx hy hne

theorem neumanSandor_iff {r:ℝ} (hr:1<r) :
    (∀ x y:ℝ,0<x→0<y→x≠y→pairNS x y<average r x y) ↔ 5/3≤r := by
  rw [←NS_iff hr,←pair_iff NS (fun t=>(1+M r t)/2)]
  constructor <;> intro H x y hx hy hne
  · have H' := H x y hx hy hne
    rw [(pair_norm hx hy hne).2.2,average_norm hx hy hne] at H'
    exact H'
  · rw [(pair_norm hx hy hne).2.2,average_norm hx hy hne]
    exact H x y hx hy hne

theorem firstSeiffert_normalization (r:ℝ) :
    (∀ x y:ℝ,0<x→0<y→x≠y→average r x y<pairP x y) ↔
       (∀ t∈Ioo (0:ℝ) 1,(1+M r t)/2<P t) := by
  rw [←pair_iff (fun t=>(1+M r t)/2) P]
  constructor <;> intro H x y hx hy hne
  · have H' := H x y hx hy hne
    rw [(pair_norm hx hy hne).2.1,average_norm hx hy hne] at H'
    exact H'
  · rw [(pair_norm hx hy hne).2.1,average_norm hx hy hne]
    exact H x y hx hy hne

theorem firstSeiffert_sharp :
    stationaryPairs.Finite ∧
    ∃ θ:ℝ, 0<θ ∧ θ<1/3 ∧ IsLeast (Prod.snd '' stationaryPairs) θ ∧
      (∀ r:ℝ,(∀ x y:ℝ,0<x→0<y→x≠y→average r x y < pairP x y) ↔ r<θ) ∧
      (∃ x y:ℝ,0<x ∧ 0<y ∧ x≠y ∧ average θ x y=pairP x y) := by
  refine ⟨stationaryPairs_finite,?_⟩
  obtain ⟨θ,h0,h1,hle,H,t,ht,hEq⟩ := P_threshold_exists
  refine ⟨θ,h0,h1,hle,fun r => (firstSeiffert_normalization r).trans (H r),?_⟩
  have hx : 0<1+t := by linarith [ht.1]
  have hy : 0<1-t := by linarith [ht.2]
  have hne : 1+t≠1-t := by intro he; linarith [ht.1]
  have ha : arith (1+t) (1-t)=1 := by unfold arith; ring
  have ht' : ratio (1+t) (1-t)=t := by
    unfold ratio
    rw [show 1+t+(1-t)=2 by ring,show 1+t-(1-t)=2*t by ring,abs_of_pos (by linarith [ht.1] : 0<2*t)]
    ring
  refine ⟨1+t,1-t,hx,hy,hne,?_⟩
  rw [average_norm hx hy hne,(pair_norm hx hy hne).2.1,ha,ht',one_mul,one_mul]
  exact hEq

theorem firstSeiffert_proposed_false :
    ¬ (∀ x y:ℝ,0<x→0<y→x≠y→average rP x y<pairP x y) :=
  fun h=>P_proposed_false ((firstSeiffert_normalization rP).1 h)

theorem firstSeiffert_one_third_false :
    ¬ (∀ x y:ℝ,0<x→0<y→x≠y→average (1/3) x y<pairP x y) :=
  fun h=>P_one_third_false ((firstSeiffert_normalization (1/3)).1 h)

end
end Seiffert
#print axioms Seiffert.signed_formulas
#print axioms Seiffert.pairPower_norm
#print axioms Seiffert.secondSeiffert_iff
#print axioms Seiffert.neumanSandor_iff
#print axioms Seiffert.firstSeiffert_sharp
#print axioms Seiffert.firstSeiffert_proposed_false
#print axioms Seiffert.firstSeiffert_one_third_false
#print axioms Seiffert.s_analytic
#print axioms Seiffert.s_limit_zero
#print axioms Seiffert.s_limit_one
