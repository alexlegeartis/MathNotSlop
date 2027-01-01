import Tail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace HardyDev
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Interval

def primitive (a t:ℝ):ℝ:=
  if t=0 then 0 else k a*((b a-Real.log t)⁻¹-t/(b a)^2)

lemma primitive_zero (a:ℝ):primitive a 0=0:=by simp [primitive]

lemma primitive_one {a:ℝ}(ha:0<a):primitive a 1=a:=by
  have B:=b_pos ha
  have B1:=b_minus_pos ha
  simp only [primitive,one_ne_zero,if_false,Real.log_one,sub_zero]
  unfold k
  field_simp [B.ne',B1.ne']
  <;> ring

lemma primitive_tendsto_zero {a:ℝ}(ha:0<a):Tendsto (primitive a) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:Tendsto (fun t:ℝ=> -(Real.log t)) (𝓝[>] (0:ℝ)) atTop:=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have D:Tendsto (fun t:ℝ=>b a-Real.log t) (𝓝[>] (0:ℝ)) atTop:=by
    apply tendsto_atTop_mono _ L
    intro t
    linarith [b_pos ha]
  have V:Tendsto (fun t:ℝ=>(b a-Real.log t)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0):=D.inv_tendsto_atTop
  have T:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have P:= (V.sub (T.div_const ((b a)^2))).const_mul (k a)
  have PP:Tendsto (fun t:ℝ=>k a*((b a-Real.log t)⁻¹-t/(b a)^2)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using P
  apply PP.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have tp:0<t:=ht
  simp [primitive,tp.ne']

lemma primitive_hasDeriv {a t:ℝ}(ha:0<a)(ht:0<t)(h1:t≤1):
    HasDerivAt (primitive a) (raw a (1/t)) t:=by
  have D:0<b a-Real.log t:=by linarith [b_pos ha,Real.log_nonpos ht.le h1]
  have L:= (Real.hasDerivAt_log ht.ne').const_sub (b a)
  have L' := L.fun_inv D.ne'
  have H := (L'.fun_sub ((hasDerivAt_id t).div_const ((b a)^2))).const_mul (k a)
  have E:k a*(-(-t⁻¹)/(b a-Real.log t)^2-1/(b a)^2)=raw a (1/t):=by
    rw [raw_right a ((le_div_iff₀ ht).mpr (by simpa using h1)),tail,d]
    simp only [one_div,Real.log_inv,neg_neg,sub_eq_add_neg]
  rw [←E]
  apply H.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht.ne'] with z hz
  simp [primitive,hz]

lemma primitive_cont {a:ℝ}(ha:0<a):ContinuousOn (primitive a) (Icc 0 1):=by
  intro t ht
  rcases ht.1.eq_or_lt with E|E
  · subst t
    have H:ContinuousWithinAt (primitive a) (Ioi 0) 0:=by
      change Tendsto (primitive a) (𝓝[>] (0:ℝ)) (𝓝 (primitive a 0))
      rw [primitive_zero]
      exact primitive_tendsto_zero ha
    apply H.insert.mono
    intro t ht
    rcases ht.1.eq_or_lt with E|E
    · exact Or.inl E.symm
    · exact Or.inr E
  · exact (primitive_hasDeriv ha E ht.2).continuousAt.continuousWithinAt

/-- The nonnegative integrand near zero really is integrable.
Its explicit antiderivative extends continuously to zero. -/
theorem first_integral {a:ℝ}(ha:0<a):
    IntervalIntegrable (fun t:ℝ=>raw a (1/t)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1,raw a (1/t))=a:=by
  have HC:=primitive_cont ha
  have HD:∀t∈Ioo (0:ℝ) 1,HasDerivAt (primitive a) (raw a (1/t)) t:=
    fun t ht=>primitive_hasDeriv ha ht.1 ht.2.le
  have HN:∀t∈Ioo (0:ℝ) 1,0≤raw a (1/t):=by
    intro t ht
    exact f_nonneg (gen a ha) ((le_div_iff₀ ht.1).mpr (by simpa using ht.2.le))
  have HH:=intervalIntegral.integrableOn_deriv_of_nonneg HC HD HN
  have HI:IntervalIntegrable (fun t:ℝ=>raw a (1/t)) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr HH
  refine ⟨HI,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one HC HD HI,
    primitive_zero,primitive_one ha,sub_zero]

lemma second_deriv {a t:ℝ}(ht:1≤t):
    HasDerivAt (fun t:ℝ=>Real.log t-t) (raw a (1/t)) t:=by
  have tp:0<t:=zero_lt_one.trans_le ht
  rw [raw_left a ((div_le_iff₀ tp).mpr (by simpa using ht)),one_div]
  exact (Real.hasDerivAt_log tp.ne').fun_sub (hasDerivAt_id t)

theorem second_integral {a h:ℝ}(ha:0<a)(hh:1≤h):
    IntervalIntegrable (fun t:ℝ=>raw a (1/t)) volume 1 h ∧
    (∫ t in (1:ℝ)..h,raw a (1/t))=Real.log h-h+1:=by
  have HC:ContinuousOn (fun t:ℝ=>Real.log t-t) (Icc 1 h):=
    fun t ht=>(second_deriv (a:=a) ht.1).continuousAt.continuousWithinAt
  have HD:∀t∈Ioo (1:ℝ) h,HasDerivAt (fun t:ℝ=>Real.log t-t) (raw a (1/t)) t:=
    fun t ht=>second_deriv ht.1.le
  have IC:ContinuousOn (fun t:ℝ=>raw a (1/t)) (Icc 1 h):=by
    apply (raw_cont ha).comp (continuousOn_const.div continuousOn_id (fun t ht=>ne_of_gt (zero_lt_one.trans_le ht.1)))
    intro t ht
    exact div_pos zero_lt_one (zero_lt_one.trans_le ht.1)
  have HI:IntervalIntegrable (fun t:ℝ=>raw a (1/t)) volume 1 h:=IC.intervalIntegrable_of_Icc hh
  refine ⟨HI,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh HC HD HI,Real.log_one]
  ring

def parameter (H:ℝ):ℝ:=H-1-Real.log H

lemma parameter_pos {H:ℝ}(hH:1<H):0<parameter H:=by
  unfold parameter
  linarith [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hH) hH.ne']

theorem prescribed_integral {H:ℝ}(hH:1<H):
    IntervalIntegrable (fun t:ℝ=>raw (parameter H) (1/t)) volume 0 1 ∧
    IntervalIntegrable (fun t:ℝ=>raw (parameter H) (1/t)) volume 0 H ∧
    (∫ t in (0:ℝ)..H,raw (parameter H) (1/t))=0:=by
  have a:=parameter_pos hH
  have F:=first_integral a
  have S:=second_integral a hH.le
  refine ⟨F.1,F.1.trans S.1,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals F.1 S.1,F.2,S.2]
  unfold parameter
  ring

end
end HardyDev
