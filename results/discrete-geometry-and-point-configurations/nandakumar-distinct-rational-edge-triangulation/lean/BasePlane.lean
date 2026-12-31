import Geometry
import Order
namespace Nandakumar
noncomputable section
open Set
open scoped ENNReal
def gp (v : V) : P := ((v.1:ℝ),(v.2:ℝ))
def liftL (L : ℝ) : P →ₗ[ℝ] P where
  toFun z := (L*(z.1+z.2/2),L*Real.sqrt 3*z.2/2)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' r z := by ext <;> simp <;> ring
def unliftL (L : ℝ) : P →ₗ[ℝ] P where
  toFun z := (z.1/L-z.2/(L*Real.sqrt 3),2*z.2/(L*Real.sqrt 3))
  map_add' a b := by ext <;> simp <;> ring
  map_smul' r z := by ext <;> simp <;> ring
def base (L : ℝ) (v : V) := liftL L (gp v)
lemma sqrt3_pos : 0<Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
lemma sqrt3_sq : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
lemma sqrt3_ge_one : 1≤Real.sqrt (3:ℝ) := by nlinarith [sqrt3_pos,sqrt3_sq]
lemma sqrt3_le_two : Real.sqrt (3:ℝ)≤2 := by nlinarith [sqrt3_pos,sqrt3_sq]
lemma lift_unlift (L : ℝ) (hL : 0<L) (z : P) : liftL L (unliftL L z)=z := by
  apply Prod.ext <;> dsimp [liftL,unliftL] <;> field_simp [hL.ne',sqrt3_pos.ne'] <;> ring
lemma unlift_lift (L : ℝ) (hL : 0<L) (z : P) : unliftL L (liftL L z)=z := by
  apply Prod.ext <;> dsimp [liftL,unliftL] <;> field_simp [hL.ne',sqrt3_pos.ne'] <;> ring
lemma lift_norm (L : ℝ) (hL : 0<L) (z : P) : ‖liftL L z‖≤2*L*‖z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  simp only [liftL,LinearMap.coe_mk,AddHom.coe_mk,Real.norm_eq_abs]
  let M := max |z.1| |z.2|
  have H1 : |z.1|≤M := le_max_left _ _
  have H2 : |z.2|≤M := le_max_right _ _
  have hm : 0≤M := (abs_nonneg _).trans H1
  apply max_le
  · rw [abs_mul,abs_of_nonneg hL.le]
    have H := abs_add_le z.1 (z.2/2)
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
    nlinarith [mul_le_mul_of_nonneg_left H hL.le,mul_le_mul_of_nonneg_left H1 hL.le,mul_le_mul_of_nonneg_left H2 hL.le]
  · rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hL.le,abs_of_nonneg sqrt3_pos.le,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have H := mul_le_mul_of_nonneg_left H2 (mul_nonneg hL.le sqrt3_pos.le)
    have HH := mul_le_mul_of_nonneg_left sqrt3_le_two (mul_nonneg hL.le hm)
    nlinarith
lemma unlift_norm (L : ℝ) (hL : 0<L) (z : P) : ‖unliftL L z‖≤(4/L)*‖z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  simp only [unliftL,LinearMap.coe_mk,AddHom.coe_mk,Real.norm_eq_abs]
  let M := max |z.1| |z.2|
  have H1 : |z.1|≤M := le_max_left _ _
  have H2 : |z.2|≤M := le_max_right _ _
  have hm : 0≤M := (abs_nonneg _).trans H1
  have H3 : |z.2|/(L*Real.sqrt 3)≤M/L := by
    apply (div_le_div_iff₀ (mul_pos hL sqrt3_pos) hL).2
    have H := mul_le_mul_of_nonneg_left H2 hL.le
    have HH := mul_le_mul_of_nonneg_left sqrt3_ge_one (mul_nonneg hm hL.le)
    nlinarith
  have H4 : |z.1|/L≤M/L := div_le_div_of_nonneg_right H1 hL.le
  apply max_le
  · have H := abs_sub_le (z.1/L) (0:ℝ) (z.2/(L*Real.sqrt 3))
    simp only [sub_zero,zero_sub,abs_neg,abs_div,abs_mul,abs_of_nonneg hL.le,abs_of_nonneg sqrt3_pos.le] at H
    apply H.trans
    have HH : 0≤M/L := by positivity
    change _ ≤ 4/L*M
    calc
      _ ≤ 4*(M/L) := by linarith
      _ = _ := by ring
  · rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hL.le,abs_of_nonneg sqrt3_pos.le,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have HH : 0≤M/L := by positivity
    calc
      _ = 2*(|z.2|/(L*Real.sqrt 3)) := by ring
      _ ≤ 4*(M/L) := by linarith
      _ = _ := by change _=4/L*M; ring
lemma lift_dist (L : ℝ) (hL : 0<L) (x y : P) : dist (liftL L x) (liftL L y)≤2*L*dist x y := by
  rw [dist_eq_norm,←map_sub,dist_eq_norm]
  exact lift_norm L hL _
lemma unlift_dist (L : ℝ) (hL : 0<L) (x y : P) : dist (unliftL L x) (unliftL L y)≤(4/L)*dist x y := by
  rw [dist_eq_norm,←map_sub,dist_eq_norm]
  exact unlift_norm L hL _
lemma gp_add (u v : V) : gp (u+v)=gp u+gp v := by ext <;> simp [gp]
lemma gp_sub (u v : V) : gp (u-v)=gp u-gp v := by ext <;> simp [gp]
lemma sqDist_base (L : ℝ) (u v : V) :
    sqDist (base L u) (base L v)=L^2*(Q (u-v):ℝ) := by
  simp [sqDist,base,liftL,gp,Q]
  push_cast
  ring_nf
  rw [sqrt3_sq]; ring
lemma Q_adj {u v : V} (h : Adj u v) : Q (u-v)=1 := by
  rw [adj_cases] at h
  rcases h with (h|h)|(h|h)|(h|h) <;> subst u <;>
    simp [Q,e1,e2,e3] <;> ring
lemma base_edge {u v : V} (h : Adj u v) (L : ℝ) (hL : 0<L) : elen (base L u) (base L v)=L := by
  have H := elen_sq (base L u) (base L v)
  rw [sqDist_base,Q_adj h] at H
  push_cast at H
  nlinarith [elen_nonneg (base L u) (base L v)]
end
end Nandakumar
#print axioms Nandakumar.base_edge
#print axioms Nandakumar.lift_unlift
