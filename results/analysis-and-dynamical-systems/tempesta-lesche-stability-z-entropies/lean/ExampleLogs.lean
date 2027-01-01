import Slope
import HighEndpoint
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace ZE
open Set Filter
open scoped BigOperators Topology

noncomputable def logGroup : GroupLog where
  L:=Real.log
  continuous_pos:=Real.continuousOn_log.mono (by intro x hx; exact ne_of_gt hx)
  strictMono_pos:=Real.strictMonoOn_log
  strictConcave_pos:=strictConcaveOn_log_Ioi
  one_zero:=Real.log_one

lemma strictConcave_power {κ:ℝ} (hk0:0<κ) (hk1:κ<1) :
    StrictConcaveOn ℝ (Ioi 0) (fun x:ℝ=>x^κ):=by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi 0) (Real.continuous_rpow_const hk0.le).continuousOn
  intro x hx
  have hx0:0<x:=hx
  change deriv (deriv (fun y:ℝ=>y^κ)) x<0
  rw [Real.deriv_rpow_const' κ]
  have D:=((Real.hasDerivAt_rpow_const (x:=x) (p:=κ-1) (Or.inl hx0.ne')).const_mul κ).deriv
  rw [D]
  exact mul_neg_of_pos_of_neg hk0 (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hx0 _))

lemma strictConvex_neg_power {κ:ℝ} (hk0:0<κ) :
    StrictConvexOn ℝ (Ioi 0) (fun x:ℝ=>x^(-κ)):=by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
  · intro x hx
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (show 0<x from hx)))).continuousWithinAt
  · intro x hx
    have hx0:0<x:=hx
    change 0<deriv (deriv (fun y:ℝ=>y^(-κ))) x
    rw [Real.deriv_rpow_const' (-κ)]
    have D:=((Real.hasDerivAt_rpow_const (x:=x) (p:=-κ-1) (Or.inl hx0.ne')).const_mul (-κ)).deriv
    rw [D]
    have H:0<(-κ)*(-κ-1):=mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [←mul_assoc]
    exact mul_pos H (Real.rpow_pos_of_pos hx0 _)

noncomputable def powerLog (κ:ℝ) (hk0:0<κ) (hk1:κ<1):GroupLog where
  L:=fun x=>(x^κ-1)/κ
  continuous_pos:=(((Real.continuous_rpow_const hk0.le).sub continuous_const).div_const κ).continuousOn
  strictMono_pos:=by
    intro x hx y hy hxy
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.rpow_lt_rpow (le_of_lt (show 0<x from hx)) hxy hk0) _) hk0
  strictConcave_pos:=by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy hxy a b ha hb hab
    have H:=(strictConcave_power hk0 hk1).2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at H ⊢
    calc
      a*((x^κ-1)/κ)+b*((y^κ-1)/κ)=(a*x^κ+b*y^κ-1)/κ:=by field_simp;nlinarith
      _<((a*x+b*y)^κ-1)/κ:=div_lt_div_of_pos_right (sub_lt_sub_right H _) hk0
  one_zero:=by rw [Real.one_rpow,sub_self,zero_div]

noncomputable def kaniLog (κ:ℝ) (hk0:0<κ) (hk1:κ<1):GroupLog where
  L:=fun x=>(x^κ-x^(-κ))/(2*κ)
  continuous_pos:=by
    have C:(ContinuousOn (fun x:ℝ=>x^(-κ)) (Ioi 0)):=by
      intro x hx
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (show 0<x from hx)))).continuousWithinAt
    exact (((Real.continuous_rpow_const hk0.le).continuousOn.sub C).div_const _)
  strictMono_pos:=by
    intro x hx y hy hxy
    have H:=Real.rpow_lt_rpow (le_of_lt (show 0<x from hx)) hxy hk0
    have J: y^(-κ)<x^(-κ):=Real.rpow_lt_rpow_of_neg (show 0<x from hx) hxy (by linarith)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  strictConcave_pos:=by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy hxy a b ha hb hab
    have H:=(strictConcave_power hk0 hk1).2 hx hy hxy ha hb hab
    have J:=(strictConvex_neg_power hk0).convexOn.2 hx hy ha.le hb.le hab
    simp only [smul_eq_mul] at H J ⊢
    calc
      a*((x^κ-x^(-κ))/(2*κ))+b*((y^κ-y^(-κ))/(2*κ))=
        (a*x^κ+b*y^κ-(a*x^(-κ)+b*y^(-κ)))/(2*κ):=by ring
      _<((a*x+b*y)^κ-(a*x+b*y)^(-κ))/(2*κ):=div_lt_div_of_pos_right (by linarith) (by positivity)
  one_zero:=by rw [Real.one_rpow,Real.one_rpow,sub_self,zero_div]

end ZE
