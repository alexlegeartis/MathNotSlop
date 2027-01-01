import Base
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

namespace HardyDev
noncomputable section
open Set

def b (a:ℝ):ℝ:=a+4
def k (a:ℝ):ℝ:=a*(b a)^2/(b a-1)
def d (a t:ℝ):ℝ:=b a+Real.log t

lemma b_four {a:ℝ}(ha:0<a):4<b a:=by unfold b;linarith
lemma b_pos {a:ℝ}(ha:0<a):0<b a:=by linarith [b_four ha]
lemma b_minus_pos {a:ℝ}(ha:0<a):0<b a-1:=by linarith [b_four ha]
lemma k_pos {a:ℝ}(ha:0<a):0<k a:=div_pos (mul_pos ha (pow_pos (b_pos ha) _)) (b_minus_pos ha)
lemma d_bound {a t:ℝ}(ha:0<a)(ht:1≤t):b a≤d a t:=by
  dsimp [d];linarith [Real.log_nonneg ht]
lemma d_pos {a t:ℝ}(ha:0<a)(ht:1≤t):0<d a t:=(b_pos ha).trans_le (d_bound ha ht)

def tail (a t:ℝ):ℝ:=k a*(t/(d a t)^2-1/(b a)^2)
def slope (a t:ℝ):ℝ:=k a*((d a t-2)/(d a t)^3)

lemma tail_one (a:ℝ):tail a 1=0:=by simp [tail,d]

lemma tail_hasDeriv {a t:ℝ}(ha:0<a)(ht:1≤t):HasDerivAt (tail a) (slope a t) t:=by
  have tp:0<t:=zero_lt_one.trans_le ht
  have dp:=d_pos ha ht
  have D:HasDerivAt (d a) (t⁻¹) t:=by
    exact (Real.hasDerivAt_log tp.ne').const_add (b a)
  have E:=((hasDerivAt_id t).fun_div (D.fun_pow 2) (pow_ne_zero _ dp.ne')).sub_const (1/(b a)^2)
  have H:=E.const_mul (k a)
  have Eq:k a*((1*(d a t)^2-t*(2*(d a t)^(2-1)*t⁻¹))/((d a t)^2)^2)=slope a t:=by
    unfold slope
    norm_num
    field_simp [tp.ne',dp.ne']
    <;> ring <;> simp
  rw [←Eq]
  exact H

lemma slope_pos {a t:ℝ}(ha:0<a)(ht:1≤t):0<slope a t:=by
  dsimp [slope]
  apply mul_pos (k_pos ha)
  exact div_pos (by linarith [d_bound ha ht,b_four ha]) (pow_pos (d_pos ha ht) _)

lemma slope_le_one {a t:ℝ}(ha:0<a)(ht:1≤t):slope a t≤1:=by
  have dp:=d_pos ha ht
  have bp:=b_pos ha
  have K:=k_pos ha
  have D:=d_bound ha ht
  have Kb:k a/(b a)^2=a/(b a-1):=by
    unfold k
    field_simp [bp.ne',(b_minus_pos ha).ne']
  calc
    _≤k a*(d a t/(d a t)^3):=mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) (pow_nonneg dp.le _)) K.le
    _=k a/(d a t)^2:=by field_simp [dp.ne']
    _≤k a/(b a)^2:=div_le_div_of_nonneg_left K.le (pow_pos bp _) (pow_le_pow_left₀ bp.le D _)
    _=a/(b a-1):=Kb
    _≤1:=(div_le_one (b_minus_pos ha)).mpr (by unfold b;linarith)

def slopeShape (z:ℝ):ℝ:=(z-2)/z^3

lemma shape_hasDeriv {z:ℝ}(hz:4≤z):
    HasDerivAt slopeShape (-2*(z-3)/z^4) z:=by
  have zp:0<z:=by linarith
  have H:=((hasDerivAt_id z).sub_const 2).fun_div ((hasDerivAt_id z).fun_pow 3) (pow_ne_zero _ zp.ne')
  have E:(1*z^3-(z-2)*(3*z^(3-1)*1))/(z^3)^2=-2*(z-3)/z^4:=by
    norm_num
    field_simp [zp.ne']
    <;> ring
  rw [←E]
  exact H

lemma shape_anti:AntitoneOn slopeShape (Ici 4):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun z hz=>(shape_hasDeriv hz).continuousAt.continuousWithinAt
  · intro z hz
    exact (shape_hasDeriv (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have H:4≤z:=interior_subset hz
    rw [(shape_hasDeriv H).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma slope_anti {a:ℝ}(ha:0<a):AntitoneOn (slope a) (Ici 1):=by
  intro x hx y hy hxy
  have D:d a x≤d a y:=by unfold d;exact add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hx) hxy) _
  have x4:4≤d a x:=by linarith [d_bound ha hx,b_four ha]
  have y4:4≤d a y:=x4.trans D
  exact mul_le_mul_of_nonneg_left (shape_anti x4 y4 D) (k_pos ha).le

lemma tail_cont {a:ℝ}(ha:0<a):ContinuousOn (tail a) (Ici 1):=
  fun t ht=>(tail_hasDeriv ha ht).continuousAt.continuousWithinAt

lemma tail_inc {a:ℝ}(ha:0<a):StrictMonoOn (tail a) (Ici 1):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (tail_cont ha)
  intro x hx
  have h:1≤x:=interior_subset hx
  rw [(tail_hasDeriv ha h).deriv]
  exact slope_pos ha h

lemma tail_concave {a:ℝ}(ha:0<a):ConcaveOn ℝ (Ici 1) (tail a):=by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) (tail_cont ha)
  · exact fun t ht=>(tail_hasDeriv ha (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(tail_hasDeriv ha (interior_subset hx)).deriv,(tail_hasDeriv ha (interior_subset hy)).deriv]
    exact slope_anti ha (interior_subset hx) (interior_subset hy) hxy

/-- Subtract the left-hand affine slope. The corrected tail is now
antitone and concave on [1,∞), making the gluing argument transparent. -/
def corrected (a t:ℝ):ℝ:=tail a t-(t-1)

lemma corrected_one (a:ℝ):corrected a 1=0:=by simp [corrected,tail_one]
lemma corrected_hasDeriv {a t:ℝ}(ha:0<a)(ht:1≤t):
    HasDerivAt (corrected a) (slope a t-1) t:=by
  exact (tail_hasDeriv ha ht).fun_sub ((hasDerivAt_id t).sub_const 1)

lemma corrected_cont {a:ℝ}(ha:0<a):ContinuousOn (corrected a) (Ici 1):=
  fun t ht=>(corrected_hasDeriv ha ht).continuousAt.continuousWithinAt

lemma corrected_anti {a:ℝ}(ha:0<a):AntitoneOn (corrected a) (Ici 1):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (corrected_cont ha)
  · exact fun t ht=>(corrected_hasDeriv ha (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h:1≤t:=interior_subset ht
    rw [(corrected_hasDeriv ha h).deriv]
    exact sub_nonpos.mpr (slope_le_one ha h)

lemma corrected_concave {a:ℝ}(ha:0<a):ConcaveOn ℝ (Ici 1) (corrected a):=by
  have C:ConvexOn ℝ (Ici (1:ℝ)) (fun t:ℝ=>t-1):=by
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy u v hu hv huv
    change u*x+v*y-1≤u*(x-1)+v*(y-1)
    nlinarith
  exact (tail_concave ha).sub C

/-- Equivalent to t−1 for t≤1 and the explicit logarithmic tail for
t≥1. Expressing the splice via max gives a concise concavity proof. -/
def raw (a t:ℝ):ℝ:=t-1+corrected a (max 1 t)

lemma raw_left (a:ℝ){t:ℝ}(ht:t≤1):raw a t=t-1:=by simp [raw,max_eq_left ht,corrected_one]
lemma raw_right (a:ℝ){t:ℝ}(ht:1≤t):raw a t=tail a t:=by
  rw [raw,max_eq_right ht,corrected]
  ring

lemma raw_cont {a:ℝ}(ha:0<a):ContinuousOn (raw a) (Ioi 0):=by
  unfold raw
  apply ContinuousOn.add (continuous_id.sub continuous_const).continuousOn
  have M:Continuous (fun t:ℝ=>max 1 t):=continuous_const.max continuous_id
  apply (corrected_cont ha).comp M.continuousOn
  intro t ht
  exact le_max_left (1:ℝ) t

lemma raw_inc {a:ℝ}(ha:0<a):StrictMonoOn (raw a) (Ioi 0):=by
  intro x hx y hy hxy
  by_cases Y:y≤1
  · rw [raw_left a (hxy.le.trans Y),raw_left a Y]
    linarith
  by_cases X:1≤x
  · rw [raw_right a X,raw_right a (X.trans hxy.le)]
    exact tail_inc ha X (X.trans hxy.le) hxy
  rw [raw_left a (le_of_not_ge X),raw_right a (le_of_not_ge Y)]
  have L:=tail_inc ha (show (1:ℝ)∈Ici (1:ℝ) from by norm_num) (show y∈Ici (1:ℝ) from le_of_not_ge Y) (lt_of_not_ge Y)
  rw [tail_one] at L
  linarith

lemma raw_concave {a:ℝ}(ha:0<a):ConcaveOn ℝ (Ioi 0) (raw a):=by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy u v hu hv huv
  let z:=u*(max 1 x)+v*(max 1 y)
  have z1:1≤z:=by
    have A:=mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) x) hu
    have B:=mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) y) hv
    dsimp [z]
    nlinarith
  have zxy:u*x+v*y≤z:=add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
  have L:max 1 (u*x+v*y)≤z:=max_le z1 zxy
  have H:=corrected_anti ha (show max 1 (u*x+v*y)∈Ici (1:ℝ) from le_max_left (1:ℝ) _) z1 L
  have K: u*corrected a (max 1 x)+v*corrected a (max 1 y)≤corrected a z:=
    (corrected_concave ha).2 (show max 1 x∈Ici (1:ℝ) from le_max_left (1:ℝ) _)
      (show max 1 y∈Ici (1:ℝ) from le_max_left (1:ℝ) _) hu hv huv
  change u*raw a x+v*raw a y≤raw a (u*x+v*y)
  unfold raw
  nlinarith

def gen (a:ℝ)(ha:0<a):Generator:=
  ⟨raw a,raw_cont ha,raw_inc ha,by rw [raw_left a le_rfl];norm_num⟩

lemma gen_concave (a:ℝ)(ha:0<a):ConcaveOn ℝ (Ioi 0) (gen a ha).f:=raw_concave ha

end
end HardyDev
