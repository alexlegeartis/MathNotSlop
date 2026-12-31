import Cone
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

def bilinear {X : Type*} [Fintype X] (L : Loss X) (p q : X→ℝ) : ℝ :=
  ∑i,p i*mean L q i

theorem mean_add {X : Type*} [Fintype X] (L : Loss X) (p q : X→ℝ) (i : X) :
    mean L (fun j=>p j+q j) i=mean L p i+mean L q i := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem bilinear_add_left {X : Type*} [Fintype X] (L : Loss X) (p q z : X→ℝ) :
    bilinear L (fun i=>p i+q i) z=bilinear L p z+bilinear L q z := by
  simp [bilinear,add_mul,Finset.sum_add_distrib]

theorem bilinear_add_right {X : Type*} [Fintype X] (L : Loss X) (p q z : X→ℝ) :
    bilinear L p (fun i=>q i+z i)=bilinear L p q+bilinear L p z := by
  simp [bilinear,mean_add,mul_add,Finset.sum_add_distrib]

theorem bilinear_sym {X : Type*} [Fintype X] (L : Loss X) (hs : SymmetricLoss L) (p q : X→ℝ) :
    bilinear L p q=bilinear L q p := by
  unfold bilinear mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  rw [hs j i]; ring

def pointVec {X : Type*} [DecidableEq X] (a : X) (c : ℝ) (i : X) : ℝ :=
  if i=a then c else 0

def zeroAt {X : Type*} [DecidableEq X] (q : X→ℝ) (a i : X) : ℝ :=
  if i=a then 0 else q i

theorem point_sum {X : Type*} [Fintype X] [DecidableEq X] (a : X) (c : ℝ) :
    ∑i,pointVec a c i=c := by simp [pointVec]

theorem mean_point {X : Type*} [Fintype X] [DecidableEq X] (L : Loss X) (a i : X) (c : ℝ) :
    mean L (pointVec a c) i=L i a*c := by
  simp [mean,pointVec,mul_ite]

theorem bilinear_point_left {X : Type*} [Fintype X] [DecidableEq X] (L : Loss X) (a : X) (c : ℝ) (q : X→ℝ) :
    bilinear L (pointVec a c) q=c*mean L q a := by
  simp [bilinear,pointVec,ite_mul]

theorem zeroAt_decompose {X : Type*} [DecidableEq X] (q : X→ℝ) (a : X) :
    q=(fun i=>zeroAt q a i+pointVec a (q a) i) := by
  funext i; by_cases h : i=a <;> simp [h,zeroAt,pointVec]

theorem zeroAt_sum {X : Type*} [Fintype X] [DecidableEq X] (q : X→ℝ) (a : X) :
    (∑i,q i)=(∑i,zeroAt q a i)+q a := by
  conv_lhs=>rw [zeroAt_decompose q a]
  rw [Finset.sum_add_distrib,point_sum]

theorem zeroAt_quad {X : Type*} [Fintype X] [DecidableEq X] (L : Loss X)
    (hd : DiagonalZero L) (hs : SymmetricLoss L) (q : X→ℝ) (a : X) :
    quad L q=quad L (zeroAt q a)+2*q a*mean L (zeroAt q a) a := by
  change bilinear L q q=_
  have h := zeroAt_decompose q a
  conv_lhs=>rw [h,bilinear_add_left,bilinear_add_right,bilinear_add_right]
  rw [bilinear_sym L hs (zeroAt q a) (pointVec a (q a)),bilinear_point_left,bilinear_point_left,
    mean_point,hd a,zero_mul,mul_zero]
  change quad L (zeroAt q a) + q a * mean L (zeroAt q a) a + (q a * mean L (zeroAt q a) a + 0)=_
  ring

/-- If all coordinates except one are nonnegative, the zero-sum quadratic
form is the negative of that anchor's copositive form. -/
theorem one_negative_CND {X : Type*} [Fintype X] {L : Loss X} (h : FiniteCH L)
    (hs : SymmetricLoss L) (q : X→ℝ) (hq : ∑i,q i=0) (a : X)
    (ha : ∀j,j≠a→0≤q j) : quad L q≤0 := by
  classical
  have hw : ∀j,0≤zeroAt q a j := by
    intro j; by_cases hj : j=a <;> simp [zeroAt,hj,ha]
  have H := CH_unnormalized h (zeroAt q a) hw a
  have hS := zeroAt_sum q a
  rw [hq] at hS
  have hav : q a= -(∑i,zeroAt q a i) := by linarith
  rw [zeroAt_quad L h.2.1 hs q a,hav]
  linarith only [H]

theorem quad_neg {X : Type*} [Fintype X] (L : Loss X) (q : X→ℝ) :
    quad L (fun i=>-q i)=quad L q := by
  simpa only [neg_one_mul,neg_sq,one_pow,one_mul] using quad_scale L (-1) q

theorem quad_zero {X : Type*} [Fintype X] (L : Loss X) : quad L (fun _=>0)=0 := by
  simp [quad,mean]

theorem sign_card {X : Type*} [Fintype X] (q : X→ℝ) :
    (Finset.univ.filter (fun i=>q i<0)).card +
      (Finset.univ.filter (fun i=>0<q i)).card≤ Fintype.card X := by
  classical
  have hd : Disjoint (Finset.univ.filter (fun i=>q i<0)) (Finset.univ.filter (fun i=>0<q i)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge ((Finset.mem_filter.mp hi).2).le) ((Finset.mem_filter.mp hj).2)
  rw [←Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_univ)

theorem at_most_one_negative {X : Type*} [Fintype X] {L : Loss X} (h : FiniteCH L)
    (hs : SymmetricLoss L) (q : X→ℝ) (hq : ∑i,q i=0)
    (hc : (Finset.univ.filter (fun i=>q i<0)).card≤1) : quad L q≤0 := by
  classical
  by_cases hneg : ∃a,q a<0
  · obtain ⟨a,ha⟩ := hneg
    apply one_negative_CND h hs q hq a
    intro j hj
    by_contra! hnj
    have H := Finset.card_le_one.mp hc j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnj⟩)
      a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
    exact hj H
  · push_neg at hneg
    have he := sum_eq_zero_of_nonneg hneg hq
    rw [he]; exact le_of_eq (quad_zero L)

/-- Every zero-sum vector on at most three points has at most one negative
or at most one positive coordinate. Hence copositivity of all anchored
matrices implies full conditional negative definiteness. -/
theorem small_CH_CND {X : Type*} [Fintype X] {L : Loss X} (h : FiniteCH L)
    (hs : SymmetricLoss L) (hcard : Fintype.card X≤3) : NegDef L := by
  classical
  apply negDef_of_direct
  refine ⟨h.1,h.2.1,hs,fun q hq=>?_⟩
  have H := (sign_card q).trans hcard
  by_cases hn : (Finset.univ.filter (fun i=>q i<0)).card≤1
  · exact at_most_one_negative h hs q hq hn
  · have hp : (Finset.univ.filter (fun i=>0<q i)).card≤1 := by omega
    have he : ∑i,-q i=0 := by rw [Finset.sum_neg_distrib,hq,neg_zero]
    have hc : (Finset.univ.filter (fun i=> -q i<0)).card≤1 := by simpa only [neg_lt_zero] using hp
    have H' := at_most_one_negative h hs (fun i=>-q i) he hc
    rwa [quad_neg] at H'

theorem small_actual_CND {X : Type*} [Fintype X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Loss X} (h : CoverHartClass L) (hcard : Fintype.card X≤3) : NegDef L :=
  small_CH_CND (finiteCH_of_actual h) (symmetry h) hcard

theorem small_actual_in_cone {X : Type*} [Fintype X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Loss X} (h : CoverHartClass L) (hcard : Fintype.card X≤3) : GeneratedCone L :=
  single_generator (finite_negDef_generator (small_actual_CND h hcard))

end
end CoverHart
