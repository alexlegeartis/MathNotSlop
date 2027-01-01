import Renyi
import LowGrowth
import HighFailure
namespace ZE
open Set Filter
open scoped BigOperators Topology

lemma power_rightSlope {κ:ℝ} (hk0:0<κ) (hk1:κ<1) {x:ℝ} (hx:0<x) :
    rightSlope (powerLog κ hk0 hk1) x=(1+x)^(κ-1):=by
  have C:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
  have D:HasDerivAt (fun y:ℝ=>(1+y)^κ) (1*κ*(1+x)^(κ-1)) x:=
    C.rpow_const (Or.inl (by linarith : 1+x≠0))
  have J:= (D.sub_const 1).div_const κ
  have K:=J.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
  unfold rightSlope h powerLog
  convert K using 1
  field_simp <;> ring

lemma kani_rightSlope {κ:ℝ} (hk0:0<κ) (hk1:κ<1) {x:ℝ} (hx:0<x) :
    rightSlope (kaniLog κ hk0 hk1) x=((1+x)^(κ-1)+(1+x)^(-κ-1))/2:=by
  have C:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
  have D:HasDerivAt (fun y:ℝ=>(1+y)^κ) (1*κ*(1+x)^(κ-1)) x:=
    C.rpow_const (Or.inl (by linarith : 1+x≠0))
  have E:HasDerivAt (fun y:ℝ=>(1+y)^(-κ)) (1*(-κ)*(1+x)^(-κ-1)) x:=
    C.rpow_const (Or.inl (by linarith : 1+x≠0))
  have J:=(D.sub E).div_const (2*κ)
  have K:=J.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
  unfold rightSlope h kaniLog
  change derivWithin (fun y:ℝ=>((1+y)^κ-(1+y)^(-κ))/(2*κ)) (Ioi x) x =
    (1*κ*(1+x)^(κ-1)-1*(-κ)*(1+x)^(-κ-1))/(2*κ) at K
  rw [K]
  field_simp <;> ring

lemma power_derivative {κ:ℝ} (hk0:0<κ) (hk1:κ<1) :
    DerivativeCriterion (powerLog κ hk0 hk1):=by
  refine ⟨κ/2,by positivity,1,zero_lt_one,?_⟩
  intro x hx
  have hx0:0<x:=by linarith
  rw [power_rightSlope hk0 hk1 hx0]
  have E:(1+x)^(κ-1)*(1+x)=(1+x)^κ:=by
    rw [←Real.rpow_add_one (by linarith : 1+x≠0)]
    congr 1;ring
  have H:=mul_le_mul_of_nonneg_right (show 1+x≤2*x by linarith)
    (Real.rpow_nonneg (by linarith : 0≤1+x) (κ-1))
  change (κ/2)*(((1+x)^κ-1)/κ)≤x*(1+x)^(κ-1)
  have J:(κ/2)*(((1+x)^κ-1)/κ)=((1+x)^κ-1)/2:=by field_simp <;> ring
  rw [J,←E]
  nlinarith
lemma kani_derivative {κ:ℝ} (hk0:0<κ) (hk1:κ<1) :
    DerivativeCriterion (kaniLog κ hk0 hk1):=by
  refine ⟨κ/2,by positivity,1,zero_lt_one,?_⟩
  intro x hx
  have hx0:0<x:=by linarith
  rw [kani_rightSlope hk0 hk1 hx0]
  have E:(1+x)^(κ-1)*(1+x)=(1+x)^κ:=by
    rw [←Real.rpow_add_one (by linarith : 1+x≠0)]
    congr 1;ring
  have H:=mul_le_mul_of_nonneg_right (show 1+x≤2*x by linarith)
    (Real.rpow_nonneg (by linarith : 0≤1+x) (κ-1))
  change (κ/2)*(((1+x)^κ-(1+x)^(-κ))/(2*κ))≤x*(((1+x)^(κ-1)+(1+x)^(-κ-1))/2)
  have J:(κ/2)*(((1+x)^κ-(1+x)^(-κ))/(2*κ))=((1+x)^κ-(1+x)^(-κ))/4:=by field_simp <;> ring
  rw [J,←E]
  nlinarith [Real.rpow_nonneg (by linarith : 0≤1+x) (-κ),
    mul_nonneg hx0.le (Real.rpow_nonneg (by linarith : 0≤1+x) (-κ-1))]

lemma power_finite {κ:ℝ} (hk0:0<κ) (hk1:κ<1) : FiniteEndpoint (powerLog κ hk0 hk1):=by
  refine ⟨-1/κ,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change -1/κ≤(x^κ-1)/κ
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (show 0≤x from le_of_lt hx) κ]) hk0.le

lemma kani_not_finite {κ:ℝ} (hk0:0<κ) (hk1:κ<1) : ¬FiniteEndpoint (kaniLog κ hk0 hk1):=by
  rintro ⟨b,hb⟩
  let U:=2+|2*κ*b|
  have hU:1<U:=by unfold U;linarith [abs_nonneg (2*κ*b)]
  have hU0:0<U:=by linarith
  let x:ℝ:=(1/U)^(1/κ)
  have hx:0<x:=by unfold x;positivity
  have E:x^κ=1/U:=by unfold x;rw [←Real.rpow_mul (by positivity : 0≤1/U),show 1/κ*κ=1 by field_simp,Real.rpow_one]
  have En:x^(-κ)=U:=by rw [Real.rpow_neg hx.le,E,one_div,inv_inv]
  have I:b≤(x^κ-x^(-κ))/(2*κ):=hb ⟨x,hx,rfl⟩
  rw [E,En] at I
  have J: b*(2*κ)≤1/U-U:=(le_div_iff₀ (by positivity : 0<2*κ)).mp I
  have Iu:1/U≤1:=(div_le_one hU0).mpr hU.le
  unfold U at J
  linarith [neg_abs_le (2*κ*b)]

theorem log_classification {α:ℝ} (ha0:0<α) (ha:α≠1) : FullRange logGroup α:=by
  obtain ⟨L,H⟩:=renyi_fail logGroup (fun x _=>rfl)
  rcases lt_or_gt_of_ne ha with h|h
  · exact low_failure_full logGroup ha0 h L
  · exact high_failure_full logGroup h H

theorem power_classification {κ α:ℝ} (hk0:0<κ) (hk1:κ<1) (ha0:0<α) (ha:α≠1) :
    Stable (powerLog κ hk0 hk1) α:=by
  rcases lt_or_gt_of_ne ha with h|h
  · exact (low_stability _ ha0 h).mpr ((derivative_iff_dilation _).mp (power_derivative hk0 hk1))
  · exact finite_endpoint_stable _ (power_finite hk0 hk1) h

theorem kani_classification {κ:ℝ} (hk0:0<κ) (hk1:κ<1) :
    (∀ α:ℝ,0<α → α<1 → Stable (kaniLog κ hk0 hk1) α) ∧
    (∀ α:ℝ,1<α → FullRange (kaniLog κ hk0 hk1) α):=by
  exact ⟨fun α ha0 ha1=>(low_stability _ ha0 ha1).mpr ((derivative_iff_dilation _).mp (kani_derivative hk0 hk1)),
    fun α ha=>high_failure_full _ ha (kani_not_finite hk0 hk1)⟩
end ZE
