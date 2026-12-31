import HatMap
import Placement
namespace Nandakumar
noncomputable section
open Set Metric Function
open scoped ENNReal NNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
lemma gridMap_upper (d : V→P) {C : ℝ} (hC : 0≤C) (hd : ∀ v,‖d v‖≤C) (x y : P) :
    dist (gridMap d x) (gridMap d y) ≤ (1+12*C)*dist x y := by
  have H := interp_dist d hC hd x y
  rw [dist_eq_norm] at H
  rw [dist_eq_norm,show gridMap d x-gridMap d y=(x-y)+(interp d x-interp d y) by unfold gridMap; abel]
  calc
    _ ≤ ‖x-y‖+‖interp d x-interp d y‖ := norm_add_le _ _
    _ ≤ _ := by rw [←dist_eq_norm]; nlinarith
lemma gridMap_lower (d : V→P) {C : ℝ} (hC : 0≤C) (hd : ∀ v,‖d v‖≤C) (x y : P) :
    (1-12*C)*dist x y ≤ dist (gridMap d x) (gridMap d y) := by
  have H := interp_dist d hC hd x y
  have T : x-y=(gridMap d x-gridMap d y)-(interp d x-interp d y) := by unfold gridMap; abel
  have h := norm_sub_le (gridMap d x-gridMap d y) (interp d x-interp d y)
  rw [←T,←dist_eq_norm,←dist_eq_norm,←dist_eq_norm] at h
  nlinarith
lemma gridMap_bijective (d : V→P) {C : ℝ} (hC : 0≤C) (hsmall : 12*C<1)
    (hd : ∀ v,‖d v‖≤C) : Bijective (gridMap d) := by
  constructor
  · intro x y he
    have H := gridMap_lower d hC hd x y
    rw [he,dist_self] at H
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right H (by linarith)) dist_nonneg)
  · intro y
    let k : ℝ≥0 := ⟨12*C,by positivity⟩
    let g : P→P := fun x=>y-interp d x
    have hg : ContractingWith k g := by
      refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
      · exact_mod_cast hsmall
      · intro x z
        change dist (y-interp d x) (y-interp d z)≤12*C*dist x z
        rw [dist_eq_norm,show (y-interp d x)-(y-interp d z)=interp d z-interp d x by abel,←dist_eq_norm,dist_comm]
        exact interp_dist d hC hd x z
    let x := ContractingWith.fixedPoint g hg
    have hx : g x=x := hg.fixedPoint_isFixedPt
    refine ⟨x,?_⟩
    show x+interp d x=y
    change y-interp d x=x at hx
    calc
      _ = (y-interp d x)+interp d x := congrArg (fun z : P=>z+interp d x) hx.symm
      _ = _ := sub_add_cancel _ _

def gridHomeo (d : V→P) {C : ℝ} (hC : 0≤C) (hsmall : 12*C<1)
    (hd : ∀ v,‖d v‖≤C) : P ≃ₜ P := by
  let e := Equiv.ofBijective (gridMap d) (gridMap_bijective d hC hsmall hd)
  refine {toEquiv:=e, continuous_toFun:=?_,continuous_invFun:=?_}
  · exact (LipschitzWith.of_dist_le' (gridMap_upper d hC hd)).continuous
  · apply (LipschitzWith.of_dist_le' (K:=1/(1-12*C)) (f:=e.symm) ?_).continuous
    intro x y
    have H := gridMap_lower d hC hd (e.symm x) (e.symm y)
    change (1-12*C)*dist (e.symm x) (e.symm y) ≤ dist (e (e.symm x)) (e (e.symm y)) at H
    rw [e.apply_symm_apply,e.apply_symm_apply] at H
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (by linarith)).2 (by simpa [mul_comm] using H)
@[simp] lemma gridHomeo_apply (d : V→P) {C : ℝ} (hC : 0≤C) (hsmall : 12*C<1)
    (hd : ∀ v,‖d v‖≤C) (x : P) : gridHomeo d hC hsmall hd x=gridMap d x := rfl
def liftHomeo (L : ℝ) (hL : 0<L) : P ≃ₜ P where
  toEquiv := {toFun:=liftL L,invFun:=unliftL L,left_inv:=unlift_lift L hL,right_inv:=lift_unlift L hL}
  continuous_toFun := (LipschitzWith.of_dist_le' (lift_dist L hL)).continuous
  continuous_invFun := (LipschitzWith.of_dist_le' (unlift_dist L hL)).continuous
@[simp] lemma liftHomeo_apply (L : ℝ) (hL : 0<L) (x : P) : liftHomeo L hL x=liftL L x := rfl
@[simp] lemma liftHomeo_symm_apply (L : ℝ) (hL : 0<L) (x : P) : (liftHomeo L hL).symm x=unliftL L x := rfl

def delta {L ε : ℝ} (A : VertexAssignment L ε) (v : V) : P := unliftL L (A.f v)-gp v
lemma delta_bound {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (v : V) :
    ‖delta A v‖≤4/L*ε := by
  unfold delta
  have H := unlift_dist L hL (A.f v) (base L v)
  rw [show unliftL L (base L v)=gp v from unlift_lift L hL _,dist_eq_norm] at H
  exact H.trans (mul_le_mul_of_nonneg_left (A.close v).le (by positivity))
lemma delta_vertex {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (v : V) :
    liftL L (gp v+delta A v)=A.f v := by rw [delta,add_comm,sub_add_cancel,lift_unlift L hL]
def mapGridPhysical {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) : P ≃ₜ P :=
  (gridHomeo (delta A) (show 0≤4/L*ε by positivity) hs (delta_bound A hL)).trans (liftHomeo L hL)
def perturbHomeo {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) : P ≃ₜ P :=
  (liftHomeo L hL).symm.trans (mapGridPhysical A hL hε hs)
@[simp] lemma mapGridPhysical_apply {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (x : P) :
    mapGridPhysical A hL hε hs x=liftL L (gridMap (delta A) x) := rfl
@[simp] lemma perturbHomeo_apply {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (x : P) :
    perturbHomeo A hL hε hs x=liftL L (gridMap (delta A) (unliftL L x)) := rfl
lemma perturb_base {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (v : V) : perturbHomeo A hL hε hs (base L v)=A.f v := by
  rw [perturbHomeo_apply,base,unlift_lift L hL,gridMap_vertex,delta_vertex A hL]
lemma perturb_close {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (x : P) : elen (perturbHomeo A hL hε hs x) x≤16*ε := by
  apply (elen_le_sup _ _).trans
  rw [perturbHomeo_apply,gridMap,map_add,lift_unlift L hL,dist_eq_norm,add_comm,add_sub_cancel_right]
  have H := lift_norm L hL (interp (delta A) (unliftL L x))
  have H' := interp_bound (delta A) (delta_bound A hL) (unliftL L x)
  calc
    _ ≤ 2*(2*L*(4/L*ε)) := by gcongr; exact H.trans (mul_le_mul_of_nonneg_left H' (by positivity))
    _ = _ := by field_simp [hL.ne']; ring

lemma perturb_upper {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (x y : P) :
    elen (perturbHomeo A hL hε hs x) (perturbHomeo A hL hε hs y)
      ≤ (16*(1+12*(4/L*ε)))*elen x y := by
  rw [perturbHomeo_apply,perturbHomeo_apply]
  have H1 := elen_le_sup (liftL L (gridMap (delta A) (unliftL L x))) (liftL L (gridMap (delta A) (unliftL L y)))
  have H2 := lift_dist L hL (gridMap (delta A) (unliftL L x)) (gridMap (delta A) (unliftL L y))
  have H3 := gridMap_upper (delta A) (show 0≤4/L*ε by positivity) (delta_bound A hL) (unliftL L x) (unliftL L y)
  have H4 := unlift_dist L hL x y
  have H5 := sup_le_elen x y
  calc
    _ ≤ 2*(2*L*((1+12*(4/L*ε))*(4/L*elen x y))) := by
      refine H1.trans ?_
      gcongr
      exact H2.trans (by gcongr; exact H3.trans (by gcongr; exact H4.trans (by gcongr)))
    _ = _ := by field_simp [hL.ne']; ring

lemma perturb_lower {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (x y : P) :
    ((1-12*(4/L*ε))/16)*elen x y ≤
      elen (perturbHomeo A hL hε hs x) (perturbHomeo A hL hε hs y) := by
  let z := unliftL L x
  let w := unliftL L y
  let u := gridMap (delta A) z
  let v := gridMap (delta A) w
  have H0 : liftL L z=x := lift_unlift L hL x
  have H1 : liftL L w=y := lift_unlift L hL y
  have H2 := lift_dist L hL z w
  rw [H0,H1] at H2
  have H3 := unlift_dist L hL (liftL L u) (liftL L v)
  rw [unlift_lift L hL,unlift_lift L hL] at H3
  have H4 := gridMap_lower (delta A) (show 0≤4/L*ε by positivity) (delta_bound A hL) z w
  change _ ≤ dist u v at H4
  have H5 := sup_le_elen (liftL L u) (liftL L v)
  have H6 := elen_le_sup x y
  change _ ≤ elen (liftL L u) (liftL L v)
  have P : 0≤1-12*(4/L*ε) := by linarith
  have HH : (1-12*(4/L*ε))*elen x y ≤ 16*elen (liftL L u) (liftL L v) := by
    calc
      _ ≤ (1-12*(4/L*ε))*(4*L*dist z w) := by gcongr; linarith
      _ = 4*L*((1-12*(4/L*ε))*dist z w) := by ring
      _ ≤ 4*L*dist u v := by gcongr
      _ ≤ 4*L*((4/L)*elen (liftL L u) (liftL L v)) := by
        gcongr; exact H3.trans (by gcongr)
      _ = _ := by field_simp [hL.ne']; ring
  linarith [show ((1-12*(4/L*ε))/16)*elen x y = ((1-12*(4/L*ε))*elen x y)/16 by ring]
end
end Nandakumar
#print axioms Nandakumar.gridMap_bijective
#print axioms Nandakumar.perturbHomeo
#print axioms Nandakumar.perturb_close
#print axioms Nandakumar.perturb_lower
#print axioms Nandakumar.perturb_upper
