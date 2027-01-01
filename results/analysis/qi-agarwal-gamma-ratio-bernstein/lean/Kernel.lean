import Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Set Filter Topology
namespace GammaRatio
noncomputable section

def q (h u:ℝ) : ℝ := if u=0 then 1 else (1-Real.exp (-h*u))/(h*(1-Real.exp (-u)))
lemma q_zero (h:ℝ) : q h 0=1 := by simp [q]
lemma q_eq {h u:ℝ} (hu:0<u) : q h u=(1-Real.exp (-h*u))/(h*(1-Real.exp (-u))) := by
  simp [q,hu.ne']
lemma denom_pos {u:ℝ} (hu:0<u) : 0<1-Real.exp (-u) := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.2 (by linarith))
lemma q_pos {h u:ℝ} (hh:0<h) (hu:0≤u) : 0<q h u := by
  rcases hu.eq_or_lt with he|hu
  · simp [← he,q_zero]
  rw [q_eq hu]
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.2 (by nlinarith))) (mul_pos hh (denom_pos hu))
lemma q_le_one {h u:ℝ} (hh:1≤h) (hu:0≤u) : q h u≤1 := by
  rcases hu.eq_or_lt with he|hu
  · simp [← he,q_zero]
  have hh0 : 0<h := by linarith
  have hw : 0≤1/h := by positivity
  have hw' : 0≤1-1/h := sub_nonneg.mpr ((div_le_iff₀ hh0).2 (by simpa using hh))
  have hcv := convexOn_exp.2 (Set.mem_univ (-h*u)) (Set.mem_univ (0:ℝ)) hw hw' (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hcv
  rw [show 1/h*(-h*u)= -u by field_simp] at hcv
  rw [q_eq hu,div_le_one (mul_pos hh0 (denom_pos hu))]
  have hm := mul_le_mul_of_nonneg_left hcv hh0.le
  have he : h*(1/h*Real.exp (-h*u)+(1-1/h))=Real.exp (-h*u)+h-1 := by field_simp; ring
  rw [he] at hm
  linarith

lemma q_one {u:ℝ} (hu:0≤u) : q 1 u=1 := by
  rcases hu.eq_or_lt with he|hu
  · simp [←he,q_zero]
  rw [q_eq hu,neg_mul,one_mul,one_mul,div_self (denom_pos hu).ne']

lemma q_diff {h u:ℝ} (hh:0<h) (hu:0<u) : DifferentiableAt ℝ (q h) u := by
  have hf : DifferentiableAt ℝ (fun t:ℝ=>(1-Real.exp (-h*t))/(h*(1-Real.exp (-t)))) u := by
    apply DifferentiableAt.div
    · fun_prop
    · fun_prop
    · exact (mul_pos hh (denom_pos hu)).ne'
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact q_eq ht

lemma q_cont_zero {h:ℝ} (hh:0<h) : ContinuousWithinAt (q h) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  unfold ContinuousWithinAt
  rw [q_zero]
  have hnum : HasDerivAt (fun t:ℝ=>1-Real.exp (-h*t)) h 0 := by
    have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      ((Real.hasDerivAt_exp (-h*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (-h)))
    convert hd using 1 <;> first | rfl | (simp [Function.comp_def,Pi.sub_apply,Pi.div_apply,id_eq] <;> ring)
  have hden : HasDerivAt (fun t:ℝ=>1-Real.exp (-t)) 1 0 := by
    have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      ((Real.hasDerivAt_exp (-(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).neg))
    convert hd using 1 <;> first | rfl | (simp [Function.comp_def,Pi.sub_apply,Pi.div_apply,id_eq] <;> ring)
  have hn := hnum.tendsto_slope_zero_right
  have hd := hden.tendsto_slope_zero_right
  simp only [zero_add,mul_zero,Real.exp_zero,sub_self,sub_zero,smul_eq_mul,neg_zero] at hn hd
  have ht := hn.div (tendsto_const_nhds (x:=h) |>.mul hd) (by simpa using hh.ne')
  rw [mul_one,div_self hh.ne'] at ht
  apply ht.congr'
  filter_upwards [show ∀ᶠ u:ℝ in 𝓝[>]0,0<u from self_mem_nhdsWithin] with u hu
  change (u⁻¹*(1-Real.exp (-h*u)))/(h*(u⁻¹*(1-Real.exp (-u)))) = q h u
  rw [q_eq hu]
  field_simp [(denom_pos hu).ne',hh.ne',hu.ne']

lemma q_cont {h:ℝ} (hh:0<h) : ContinuousOn (q h) (Ici 0) := by
  intro u hu
  rcases (show 0≤u from hu).eq_or_lt with he|hu
  · rw [←he]; exact q_cont_zero hh
  · exact (q_diff hh hu).continuousAt.continuousWithinAt

lemma uq_eq {h u:ℝ} (hu:0<u) : u*q h u=(u/(1-Real.exp (-u)))*(1-Real.exp (-h*u))/h := by
  rw [q_eq hu]
  by_cases hh:h=0
  · simp [hh]
  field_simp [(denom_pos hu).ne']

lemma aux_increasing : MonotoneOn (fun u:ℝ=>u/(1-Real.exp (-u))) (Ioi 0) := by
  have hD (u:ℝ) (hu:0<u) : HasDerivAt (fun t:ℝ=>t/(1-Real.exp (-t)))
      ((1-Real.exp (-u)-u*Real.exp (-u))/(1-Real.exp (-u))^2) u := by
    have hden := (hasDerivAt_const u (1:ℝ)).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg)
    have hd := (hasDerivAt_id u).div hden (denom_pos hu).ne'
    convert hd using 1 <;> first | rfl | (simp [Function.comp_def,Pi.sub_apply,Pi.div_apply,id_eq] <;> ring)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro u hu; exact (hD u hu).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro u hu; exact (hD u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro u hu
    rw [(hD u hu).deriv]
    apply div_nonneg _ (sq_nonneg _)
    have he := Real.add_one_le_exp u
    have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-u)).le
    rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at hm
    linarith

lemma uq_increasing {h:ℝ} (hh:0<h) : MonotoneOn (fun u:ℝ=>u*q h u) (Ici 0) := by
  intro u hu v hv huv
  change 0≤u at hu
  change 0≤v at hv
  change u*q h u≤v*q h v
  rcases hu.eq_or_lt with he|hu
  · rw [←he,zero_mul]; exact mul_nonneg hv (q_pos hh hv).le
  have hv' : 0<v := hu.trans_le huv
  rw [uq_eq hu,uq_eq hv']
  apply div_le_div_of_nonneg_right _ hh.le
  apply mul_le_mul (aux_increasing hu hv' huv)
  · exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) _
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  · exact div_nonneg hv (denom_pos hv').le

/-- The established positive-half-line log convexity of q is QGC 2006 Lemma 1,
extended continuously at zero. Scaling by 1/h only adds a constant to the logarithm. -/
def KernelLogConvex : Prop := ∀ h:ℝ, 1<h → ConvexOn ℝ (Ici 0) (fun u=>Real.log (q h u))

lemma logq_diff {h u:ℝ} (hh:0<h) (hu:0<u) : DifferentiableAt ℝ (fun u=>Real.log (q h u)) u :=
  (q_diff hh hu).log (q_pos hh hu.le).ne'

end
end GammaRatio
