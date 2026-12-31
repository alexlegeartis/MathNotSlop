import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
open Real Set Filter Function
open scoped Topology
namespace Raissouli

scoped notation "S" => Real.sinh
scoped notation "C" => Real.cosh
scoped notation "T" => Real.tanh

-- Reconstruct the derivative identities from the defining real exponential
-- expressions; the optional Mathlib DerivHyp module is not in the cache.
theorem sinh_deriv (x:ℝ) : HasDerivAt S (C x) x := by
  have E := Real.hasDerivAt_exp x
  have N := (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
  have H := (E.sub N).div_const 2
  have hfun : S=(fun y:ℝ=>(Real.exp y-Real.exp (-y))/2) := funext Real.sinh_eq
  have he : C x=(Real.exp x-Real.exp (-x)*(-1))/2 := by rw [Real.cosh_eq]; ring
  rw [hfun,he]
  exact H

theorem cosh_deriv (x:ℝ) : HasDerivAt C (S x) x := by
  have E := Real.hasDerivAt_exp x
  have N := (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)
  have H := (E.add N).div_const 2
  have hfun : C=(fun y:ℝ=>(Real.exp y+Real.exp (-y))/2) := funext Real.cosh_eq
  have he : S x=(Real.exp x+Real.exp (-x)*(-1))/2 := by rw [Real.sinh_eq]; ring
  rw [hfun,he]
  exact H

theorem tanh_deriv (x:ℝ) : HasDerivAt T (1/(C x)^2) x := by
  have H := (sinh_deriv x).div (cosh_deriv x) (Real.cosh_pos x).ne'
  have hfun : T=(fun y:ℝ=>S y/C y) := funext Real.tanh_eq_sinh_div_cosh
  have he : (C x*C x-S x*S x)/(C x)^2=1/(C x)^2 := by
    rw [← sq,← sq,Real.cosh_sq_sub_sinh_sq]
  rw [hfun]
  exact he ▸ H

theorem sinh_cont : Continuous S := continuous_iff_continuousAt.mpr fun x=>(sinh_deriv x).continuousAt
theorem cosh_cont : Continuous C := continuous_iff_continuousAt.mpr fun x=>(cosh_deriv x).continuousAt
theorem tanh_cont : Continuous T := continuous_iff_continuousAt.mpr fun x=>(tanh_deriv x).continuousAt

theorem Spos {t:ℝ} (ht:0<t) : 0<S t := by
  rw [Real.sinh_eq]
  have H : Real.exp (-t)<Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem Snonneg {t:ℝ} (ht:0≤t) : 0≤S t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,Real.sinh_zero]
  · exact (Spos h).le

theorem Cpos (t:ℝ) : 0<C t := Real.cosh_pos t
theorem Cone (t:ℝ) : 1≤C t := by
  have H := Real.cosh_sq_sub_sinh_sq t
  have hC := Cpos t
  nlinarith [sq_nonneg (S t)]

theorem CgtOne {t:ℝ} (ht:0<t) : 1<C t := by
  have H := Real.cosh_sq_sub_sinh_sq t
  have hS := Spos ht
  have hC := Cpos t
  nlinarith [sq_pos_of_pos hS]

theorem SltC (t:ℝ) : S t<C t := Real.sinh_lt_cosh t

theorem Tpos {t:ℝ} (ht:0<t) : 0<T t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Spos ht) (Cpos t)
theorem TltOne (t:ℝ) : T t<1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (div_lt_iff₀ (Cpos t)).mpr (by simpa using SltC t)

theorem sinh_strict : StrictMono S := strictMono_of_hasDerivAt_pos sinh_deriv Cpos
theorem cosh_strict : StrictMonoOn C (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) cosh_cont.continuousOn
  intro t ht
  rw [(cosh_deriv t).deriv,interior_Ici] at *
  exact Spos ht

theorem Sgt {t:ℝ} (ht:0<t) : t<S t := by
  have H : StrictMonoOn (fun x:ℝ=>S x-x) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (sinh_cont.sub continuous_id).continuousOn
    intro x hx
    rw [((sinh_deriv x).sub (hasDerivAt_id x)).deriv]
    rw [interior_Ici] at hx
    linarith [CgtOne hx]
  have H' := H (show (0:ℝ) ∈ Ici 0 by simp) ht.le ht
  simpa only [Real.sinh_zero,sub_self,sub_pos] using H'

theorem Sgt_le {t:ℝ} (ht:0≤t) : t≤S t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,Real.sinh_zero]
  · exact (Sgt h).le

theorem Tlt {t:ℝ} (ht:0<t) : T t<t := by
  have H : StrictMonoOn (fun x:ℝ=>x-T x) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_id.sub tanh_cont).continuousOn
    intro x hx
    rw [((hasDerivAt_id x).sub (tanh_deriv x)).deriv]
    rw [interior_Ici] at hx
    have hc := CgtOne hx
    have H' : 1/(C x)^2<1 := (div_lt_iff₀ (sq_pos_of_pos (Cpos x))).mpr (by nlinarith)
    linarith
  have H' := H (show (0:ℝ) ∈ Ici 0 by simp) ht.le ht
  simpa only [Real.tanh_zero,sub_self,sub_pos] using H'

theorem Cquadratic {t:ℝ} (ht:0≤t) : 1+t^2/2≤C t := by
  have H : MonotoneOn (fun t:ℝ=>C t-1-t^2/2) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) ((cosh_cont.sub continuous_const).sub (continuous_id.pow 2 |>.div_const 2)).continuousOn
    · intro x hx
      exact (((cosh_deriv x).sub_const 1).sub (((hasDerivAt_id x).pow 2).div_const 2)).differentiableAt.differentiableWithinAt
    · intro x hx
      have H := ((cosh_deriv x).sub_const 1).sub (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
      have hd : HasDerivAt (fun y:ℝ=>C y-1-y^2/2) (S x-x) x := by
        convert H using 1 <;> try rfl
        · funext y
          change C y-1-y^2/2 = C y-1-y*y/2
          ring
        · change S x-x = S x-(1*x+x*1)/2
          ring
      change 0≤deriv (fun y:ℝ=>C y-1-y^2/2) x
      rw [hd.deriv]
      rw [interior_Ici] at hx
      linarith [Sgt_le (le_of_lt hx)]
  have H' := H (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  norm_num at H'
  linarith

theorem C_le_exp {t:ℝ} (ht:0≤t) : C t≤Real.exp t := by
  linarith [Real.cosh_add_sinh t,Snonneg ht]

theorem S_le_exp (t:ℝ) : S t≤Real.exp t := by
  linarith [Real.cosh_add_sinh t,Cpos t]

-- Continuous extension of sinh(t)/t, equal to one at zero.
def Sratio (t:ℝ) : ℝ := if t=0 then 1 else S t/t

theorem Sratio_zero : Sratio 0=1 := by simp [Sratio]
theorem Sratio_eq {t:ℝ} (ht:t≠0) : Sratio t=S t/t := by simp [Sratio,ht]

theorem Sratio_limit : Tendsto (fun t:ℝ=>S t/t) (𝓝[≠] 0) (𝓝 1) := by
  have H := (sinh_deriv 0).tendsto_slope_zero
  simpa [Real.cosh_zero,Real.sinh_zero,div_eq_mul_inv,mul_comm] using H

theorem Sratio_cont : Continuous Sratio := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h:t=0
  · subst t
    rw [ContinuousAt,Sratio_zero,← nhdsWithin_univ]
    rw [← Set.compl_union_self ({0}:Set ℝ),nhdsWithin_union]
    apply tendsto_sup.mpr
    constructor
    · apply Sratio_limit.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Sratio_eq (by simpa using hx)).symm
    · have hS : ∀ᶠ x in 𝓝[{0}] (0:ℝ), Sratio x=1 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have he : x=0 := by simpa using hx
        simp [he,Sratio_zero]
      have he : (fun _ : ℝ=>1) =ᶠ[𝓝[{0}] (0:ℝ)] Sratio := by
        filter_upwards [hS] with x hx
        exact hx.symm
      exact tendsto_const_nhds.congr' he
  · have H := (sinh_deriv t).continuousAt.div continuous_id.continuousAt h
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with x hx
    exact Sratio_eq hx

theorem Sratio_pos {t:ℝ} (ht:0≤t) : 0<Sratio t := by
  by_cases h:t=0
  · simp [h,Sratio_zero]
  · rw [Sratio_eq h]
    exact div_pos (Spos (lt_of_le_of_ne ht (Ne.symm h))) (lt_of_le_of_ne ht (Ne.symm h))

theorem Sratio_deriv {t:ℝ} (ht:t≠0) :
    HasDerivAt Sratio ((C t*t-S t)/t^2) t := by
  have H := (sinh_deriv t).div (hasDerivAt_id t) ht
  have he : (C t*id t-S t*1)/(id t)^2=(C t*t-S t)/t^2 := by simp
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds ht] with x hx
  exact Sratio_eq hx
end Raissouli
