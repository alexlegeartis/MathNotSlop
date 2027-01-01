import Core
import PairDomain
open Real Set
open scoped Classical
namespace Seiffert
noncomputable section

def arith (x y:ℝ) : ℝ := (x+y)/2
def ratio (x y:ℝ) : ℝ := |x-y|/(x+y)
def pairPower (r x y:ℝ) : ℝ := if r=0 then √(x*y) else (((x^r+y^r)/2):ℝ)^(1/r)
def pairT (x y:ℝ) : ℝ := |x-y|/(2*Real.arctan (ratio x y))
def pairP (x y:ℝ) : ℝ := |x-y|/(2*Real.arcsin (ratio x y))
def pairNS (x y:ℝ) : ℝ := |x-y|/(2*asinh (ratio x y))

theorem ratio_mem {x y:ℝ} (hx:0<x) (hy:0<y) (hne:x≠y) : ratio x y∈Ioo 0 1 := by
  have hs : 0<x+y := by positivity
  exact ⟨div_pos (abs_pos.2 (sub_ne_zero.mpr hne)) hs,(div_lt_one hs).2 (abs_lt.2 ⟨by linarith,by linarith⟩)⟩

theorem pairPower_norm_aux {x y:ℝ} (hx:0<x) (hy:0<y) (hle:y≤x) (hne:x≠y) (r:ℝ) :
    pairPower r x y=arith x y*M r (ratio x y) := by
  let a:=arith x y
  let t:=ratio x y
  have ha : 0<a := by dsimp [a,arith]; positivity
  have hab : 0<x+y := by positivity
  have ht := ratio_mem hx hy hne
  have ht0 : 0<t := ht.1
  have ht1 : t<1 := ht.2
  have hxt : x=a*(1+t) := by dsimp [a,t,arith,ratio]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; field_simp; ring
  have hyt : y=a*(1-t) := by dsimp [a,t,arith,ratio]; rw [abs_of_nonneg (sub_nonneg.mpr hle)]; field_simp; ring
  change pairPower r x y=a*M r t
  by_cases hr:r=0
  · subst r
    simp only [pairPower,M,if_true]
    rw [hxt,hyt,show a*(1+t)*(a*(1-t))=a^2*(1-t^2) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  · simp only [pairPower,M,if_neg hr]
    rw [hxt,hyt,Real.mul_rpow ha.le (by linarith : 0≤1+t),Real.mul_rpow ha.le (by linarith : 0≤1-t)]
    rw [show (a^r*(1+t)^r+a^r*(1-t)^r)/2=a^r*B r t by unfold B; ring]
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (B_pos r (by linarith) ht1).le,one_div,Real.rpow_rpow_inv ha.le hr]

theorem pairPower_norm {x y:ℝ} (hx:0<x) (hy:0<y) (hne:x≠y) (r:ℝ) :
    pairPower r x y=arith x y*M r (ratio x y) := by
  by_cases h:y≤x
  · exact pairPower_norm_aux hx hy h hne r
  · have H := pairPower_norm_aux hy hx (le_of_not_ge h) hne.symm r
    have he : pairPower r y x=pairPower r x y := by unfold pairPower; rw [mul_comm y x,add_comm (y^r)]
    have ha : arith y x=arith x y := by unfold arith; ring
    have ht : ratio y x=ratio x y := by unfold ratio; rw [abs_sub_comm,add_comm y x]
    rwa [he,ha,ht] at H

-- The three original normalized formulae for unequal positive pairs.
theorem pair_norm {x y:ℝ} (hx:0<x) (hy:0<y) (hne:x≠y) :
    pairT x y=arith x y*T (ratio x y) ∧ pairP x y=arith x y*P (ratio x y) ∧ pairNS x y=arith x y*NS (ratio x y) := by
  have ht:=ratio_mem hx hy hne
  have hs : x+y≠0 := by positivity
  have he (f:ℝ→ℝ) : |x-y|/(2*f (ratio x y))=arith x y*(ratio x y/f (ratio x y)) := by unfold arith ratio; field_simp
  exact ⟨by rw [pairT,T_eq ht.1]; exact he Real.arctan,by rw [pairP,P_eq ht.1]; exact he Real.arcsin,by rw [pairNS,NS_eq ht.1]; exact he asinh⟩

theorem asinh_neg (t:ℝ) : asinh (-t)=-asinh t := by
  have hs : (√(1+t^2))^2=1+t^2 := Real.sq_sqrt (by positivity)
  have he : (-t+√(1+t^2))*(t+√(1+t^2))=1 := by nlinarith
  have hi : -t+√(1+t^2)=(t+√(1+t^2))⁻¹ := by rw [←one_div]; exact (eq_div_iff (asinh_arg_pos t).ne').2 he
  unfold asinh
  rw [neg_sq,hi,Real.log_inv]

end
end Seiffert
