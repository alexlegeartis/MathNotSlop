import Functional
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
namespace Matk
open Set Filter

theorem e0_ge {a : ℝ} (ha : 0 ≤ a) : a ≤ e0 a := by
  unfold e0; linarith [Real.add_one_le_exp a]
theorem e0_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ e0 a := ha.trans (e0_ge ha)
theorem cap_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cap a := le_min ha (by norm_num)
theorem cap_le_x (a : ℝ) : cap a ≤ a := min_le_left _ _
theorem cap_mon {a b : ℝ} (h : a ≤ b) : cap a ≤ cap b := min_le_min_right _ h
theorem cap_phys_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    phys cap a b=0 := by
  unfold phys cap
  rw [min_eq_left h,min_eq_left (show a ≤ 1 by linarith),min_eq_left (show b ≤ 1 by linarith)]
  ring
theorem cap_phys_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -min a b ≤ phys cap a b ∧ phys cap a b ≤ 0 := by
  have hh1:=cap_mon (show a ≤ a+b by linarith)
  have hh2:=cap_mon (show b ≤ a+b by linarith)
  have hL1 : -a ≤ phys cap a b := by unfold phys; linarith [cap_le_x a]
  have hL2 : -b ≤ phys cap a b := by unfold phys; linarith [cap_le_x b]
  refine ⟨?_,?_⟩
  · by_cases h : a ≤ b
    · rwa [min_eq_left h]
    · rwa [min_eq_right (le_of_not_ge h)]
  · unfold phys cap
    by_cases h1 : a ≤ 1
    · by_cases h2 : b ≤ 1
      · rw [min_eq_left h1,min_eq_left h2]; linarith [min_le_left (a+b) 1]
      · rw [min_eq_left h1,min_eq_right (le_of_not_ge h2)]; linarith [min_le_right (a+b) 1]
    · rw [min_eq_right (le_of_not_ge h1)]
      have hc : 0 ≤ min b 1 := cap_nonneg hb
      linarith [min_le_right (a+b) 1]

theorem e0_phys (a b : ℝ) : phys e0 a b=e0 a*e0 b := by
  unfold phys e0
  rw [Real.exp_add]
  ring
theorem e0_prod_large {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1<a+b) :
    (1/2:ℝ)*min a b ≤ e0 a*e0 b := by
  by_cases hh : 1/2 ≤ a
  · calc
      _ ≤ (1/2:ℝ)*b := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ _ := mul_le_mul (hh.trans (e0_ge ha)) (e0_ge hb) hb (e0_nonneg ha)
  · have hb' : (1/2:ℝ) ≤ b := by linarith
    calc
      _ ≤ a*(1/2:ℝ) := by have hm:=mul_le_mul_of_nonneg_left (min_le_left a b) (by norm_num : (0:ℝ) ≤ 1/2); linarith
      _ ≤ _ := mul_le_mul (e0_ge ha) (hb'.trans (e0_ge hb)) (by norm_num) (e0_nonneg ha)

theorem e0_le_F {a : ℝ} (ha : 0 ≤ a) : e0 a ≤ F a := by
  unfold F; have hh:=mul_nonneg (by norm_num [eta] : 0 ≤ eta) (cap_nonneg ha); linarith
theorem F_le_e0_scaled {a : ℝ} (ha : 0 ≤ a) : F a ≤ (1+eta)*e0 a := by
  unfold F
  have hh := mul_le_mul_of_nonneg_left ((cap_le_x a).trans (e0_ge ha)) (by norm_num [eta] : 0 ≤ eta)
  linarith
theorem F_phys_e0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1-2*eta)*(e0 a*e0 b) ≤ phys F a b ∧ phys F a b ≤ e0 a*e0 b := by
  have he : phys F a b=phys e0 a b+eta*phys cap a b := by unfold F phys; ring
  rw [he,e0_phys]
  have h := cap_phys_bounds ha hb
  have hη : 0 ≤ eta := by norm_num [eta]
  have hu := mul_le_mul_of_nonneg_left h.2 hη
  refine ⟨?_,by linarith⟩
  by_cases hsum : a+b ≤ 1
  · rw [cap_phys_zero ha hb hsum,mul_zero,add_zero]
    have hh := mul_nonneg hη (mul_nonneg (e0_nonneg ha) (e0_nonneg hb))
    nlinarith
  · have hl := e0_prod_large ha hb (lt_of_not_ge hsum)
    have hl' : -2*(e0 a*e0 b) ≤ phys cap a b := by linarith [h.1]
    have hh := mul_le_mul_of_nonneg_left hl' hη
    nlinarith

theorem F_phys_prod {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (80/121:ℝ)*(F a*F b) ≤ phys F a b ∧ phys F a b ≤ F a*F b := by
  have h:=F_phys_e0 ha hb
  have hL := mul_le_mul (e0_le_F ha) (e0_le_F hb) (e0_nonneg hb) (F_good.nonneg ha)
  have hU := mul_le_mul (F_le_e0_scaled ha) (F_le_e0_scaled hb) (F_good.nonneg hb) (show 0 ≤ (1+eta)*e0 a from mul_nonneg (by norm_num [eta]) (e0_nonneg ha))
  have hU' : F a*F b ≤ (1+eta)^2*(e0 a*e0 b) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hU' (by norm_num : (0:ℝ) ≤ 80/121)
  refine ⟨?_,h.2.trans hL⟩
  calc
    _ ≤ (80/121:ℝ)*((1+eta)^2*(e0 a*e0 b)) := hh
    _ = (1-2*eta)*(e0 a*e0 b) := by unfold eta; ring
    _ ≤ _ := h.1

theorem F_D_prod {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (80/121:ℝ)*(s*t) ≤ D F_good s t ∧ D F_good s t ≤ s*t := by
  rw [D_phys F_good hs ht]
  have hh:=F_phys_prod (inv_nonneg F_good s) (inv_nonneg F_good t)
  rwa [g_inv F_good hs,g_inv F_good ht] at hh

theorem exponential_scalar_strict : ScalarStrict F_good 2 := by
  intro s1 t1 s2 t2 hs1 ht1 hs2 ht2
  let S:=2*(s1+s2)
  let T:=2*(t1+t2)
  change 0<S→0<T→2*(D F_good s1 t1+D F_good s2 t2)<D F_good S T
  intro hS hT
  have hh1 := (F_D_prod hs1 ht1).2
  have hh2 := (F_D_prod hs2 ht2).2
  have hh3 := (F_D_prod hS.le hT.le).1
  have hL : 2*(D F_good s1 t1+D F_good s2 t2) ≤ (1/2:ℝ)*(S*T) := by
    unfold S T
    nlinarith [mul_nonneg hs1 ht2,mul_nonneg hs2 ht1]
  have hPos : 0<S*T := mul_pos hS hT
  nlinarith
theorem exponential_triangle {x y : Vec} (hx : NN x) (hy : NN y) :
    P F_good 2 (x+y) ≤ P F_good 2 x+P F_good 2 y :=
  triangle F_good (by norm_num) exponential_scalar_strict hx hy
theorem exponential_triangle_strict {x y : Vec} (hx : NN x) (hy : NN y) (hx0 : x≠0) (hy0 : y≠0) :
    P F_good 2 (x+y)<P F_good 2 x+P F_good 2 y :=
  triangle_strict F_good (by norm_num) exponential_scalar_strict hx hy hx0 hy0

-- Explicit strict midpoint around 1, using the standard kernel-proved
-- exponential first-order remainder and a rational delta.
theorem exp_small_upper {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1+x+x^2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith
theorem F_nonconvex : ¬ ConvexOn ℝ (Ioi 0) F := by
  intro h
  let z : ℝ := 1/1000
  have hz : 0<z := by norm_num [z]
  have hz1 : z ≤ 1 := by norm_num [z]
  have hE := exp_small_upper (x:=z) (by rw [abs_of_pos hz]; exact hz1)
  have hN := exp_small_upper (x:=-z) (by rw [abs_neg,abs_of_pos hz]; exact hz1)
  have hh := h.2 (x:=1-z) (y:=1+z) (by norm_num [z] : 1-z∈Ioi (0:ℝ)) (by change 0<1+z; linarith : 1+z∈Ioi (0:ℝ))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  have hm : (1/2:ℝ)•(1-z)+(1/2:ℝ)•(1+z)=1 := by simp [smul_eq_mul]; ring
  rw [hm] at hh
  have hL : F (1-z)=Real.exp (1-z)-1+eta*(1-z) := by unfold F e0 cap; rw [min_eq_left (by linarith)]
  have hR : F (1+z)=Real.exp (1+z)-1+eta := by unfold F e0 cap; rw [min_eq_right (by linarith),mul_one]
  have hC : F 1=Real.exp 1-1+eta := by norm_num [F,e0,cap]
  rw [hC,hL,hR] at hh
  simp only [smul_eq_mul] at hh
  rw [show 1-z=1+(-z) by ring,Real.exp_add,Real.exp_add] at hh
  have hsum : Real.exp z+Real.exp (-z) ≤ 2+2*z^2 := by linarith
  have he := mul_le_mul_of_nonneg_left hsum (Real.exp_pos 1).le
  norm_num [z,eta] at he hh
  linarith [Real.exp_one_lt_three]

-- A direct quantitative check of the source Eq.(6) gap, at the same s=F(2)
-- and a=2 as in the pinned note. Set t so the inverse midpoint increment
-- is exactly r; then all 0<r ≤ 1/1000 violate the asserted interval.
def sourceY (s t : ℝ) := invG F_good ((1/2:ℝ)*F (invG F_good ((s+t)/2)-invG F_good s))
def sourceS : ℝ := F 2
def sourceT (r : ℝ) := 2*F (2+r)-F 2

theorem source_gap {r : ℝ} (hr : 0<r) (hrs : r ≤ 1/1000) :
    let s:=sourceS
    let t:=sourceT r
    let y:=sourceY s t
    0<s ∧ s<t ∧ 0<y ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ y → F (x+y)-F x<(t-s)/4 := by
  let s:=sourceS
  let t:=sourceT r
  let y:=sourceY s t
  change 0<s ∧ s<t ∧ 0<y ∧ ∀ x:ℝ,0 ≤ x→x ≤ y→F (x+y)-F x<(t-s)/4
  have hs : 0<s := F_good.pos (by norm_num : (0:ℝ)<2)
  have ht : s<t := by
    unfold s sourceS t sourceT
    have h:=F_good.mono (show (2:ℝ)∈Ici 0 by norm_num) (show (2+r:ℝ)∈Ici 0 by change 0≤2+r; linarith) (show (2:ℝ)<2+r by linarith)
    linarith
  have hmid : (s+t)/2=F (2+r) := by unfold s t sourceS sourceT; ring
  have hq : invG F_good s=2 := inv_g F_good (by norm_num : (0:ℝ) ≤ 2)
  have hFr : 0<F r := F_good.pos hr
  have hy : y=invG F_good (F r/2) := by
    unfold y sourceY
    rw [hmid,hq,inv_g F_good (by linarith : 0 ≤ 2+r),add_sub_cancel_left]
    congr 1; ring
  have hyp : 0<y := by rw [hy]; exact inv_pos F_good (by positivity)
  have hyr : y ≤ r := by
    calc
      y ≤ invG F_good (F r) := by rw [hy]; exact inv_le F_good (by positivity) hFr.le (by linarith)
      _ = r := inv_g F_good hr.le
  refine ⟨hs,ht,hyp,?_⟩
  intro x hx hxy
  have hxr : x ≤ r := hxy.trans hyr
  have hxy1 : x+y ≤ 1 := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hInc : F (x+y)-F x=Real.exp x*(Real.exp y-1)+eta*y := by
    unfold F e0 cap
    rw [min_eq_left hxy1,min_eq_left hx1,Real.exp_add]
    ring
  have hEx : Real.exp x ≤ 11/10 := by
    have hh:=exp_small_upper (x:=x) (by rw [abs_of_nonneg hx]; linarith)
    have hsq : x^2 ≤ (1/1000:ℝ)^2 := by
      exact pow_le_pow_left₀ hx (hxr.trans hrs) 2
    nlinarith
  have hEy : Real.exp y-1 ≤ (11/10:ℝ)*y := by
    have hh:=exp_small_upper (x:=y) (by rw [abs_of_nonneg hyp.le]; linarith)
    have he : y^2 ≤ (1/1000:ℝ)*y := by nlinarith [mul_le_mul_of_nonneg_right (hyr.trans hrs) hyp.le]
    nlinarith
  have hEyn : 0 ≤ Real.exp y-1 := e0_nonneg hyp.le
  have hI : F (x+y)-F x ≤ (131/100:ℝ)*r := by
    rw [hInc]
    have hh:=mul_le_mul hEx hEy hEyn (by norm_num : (0:ℝ) ≤ 11/10)
    norm_num [eta] at *
    nlinarith
  have hTarget : (2:ℝ)*r<(t-s)/4 := by
    have he2 : 4<Real.exp 2 := by
      have hh := Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      norm_num at hh
      nlinarith
    have her : r ≤ Real.exp r-1 := e0_ge hr.le
    have heq : F (2+r)-F 2=Real.exp 2*(Real.exp r-1) := by
      unfold F e0 cap
      rw [min_eq_right (by linarith : (1:ℝ) ≤ 2+r),min_eq_right (by norm_num : (1:ℝ) ≤ 2),Real.exp_add]
      ring
    unfold t sourceT s sourceS
    have h1:=mul_lt_mul_of_pos_right he2 hr
    have h2:=mul_le_mul_of_nonneg_left her (Real.exp_pos 2).le
    linarith [h1,h2,heq]
  linarith

#print axioms Matk.F_phys_prod
#print axioms Matk.exponential_triangle_strict
#print axioms Matk.F_nonconvex
#print axioms Matk.source_gap
