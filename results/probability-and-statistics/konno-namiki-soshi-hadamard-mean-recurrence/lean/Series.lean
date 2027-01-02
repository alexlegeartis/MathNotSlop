import Average
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter Finset Matrix MeasureTheory Set Real Function
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS

theorem corr_abs_real (r s : ℝ) (h : r^2+s^2=1) (hr : 0≤r) (hr1 : r<1) (j : ℕ) (k : ℝ) :
    |corr (realCoin r s h) j k|≤1 := by
  have hk : sin k^2≤1 := (sq_le_one_iff_abs_le_one _).2 (abs_sin_le_one _)
  have hθ : sin ((j:ℝ)*theta r k)^2≤1 := (sq_le_one_iff_abs_le_one _).2 (abs_sin_le_one _)
  have hd : 0<1-r^2*sin k^2 := by
    have H := mul_le_mul_of_nonneg_left hk (sq_nonneg r)
    nlinarith [show r^2<1 by nlinarith]
  have hsd : s^2≤1-r^2*sin k^2 := by nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg r)]
  have hA : 0≤2*s^2/(1-r^2*sin k^2) := div_nonneg (by positivity) hd.le
  have hB : 2*s^2/(1-r^2*sin k^2)≤2 := (div_le_iff₀ hd).2 (by linarith)
  rw [corr_real_formula r s h hr hr1]
  apply abs_le.2
  exact ⟨by linarith [mul_le_of_le_one_right hA hθ],by linarith [mul_nonneg hA (sq_nonneg (sin ((j:ℝ)*theta r k))) ]⟩

theorem corr_GF_real (r s : ℝ) (h : r^2+s^2=1) (hr : 0≤r) (hr1 : r<1)
    (z : ℝ) (hz : 0≤z) (hz1 : z<1) (k : ℝ) :
    HasSum (fun j=>corr (realCoin r s h) j k*z^j)
      ((1/(1-z))*(1-2*s^2*z*(1+z)/denom r z k)) := by
  let θ := theta r k
  let d := 1-r^2*sin k^2
  have hd : 0<d := by dsimp [d]; rw [←theta_sin_sq hr hr1]; exact sq_pos_of_ne_zero (theta_sin_ne hr hr1 k)
  have H := ScalarWalk.sineGF (2*s^2/d) θ z hz hz1
  have he (j : ℕ) : corr (realCoin r s h) j k*z^j=(1-(2*s^2/d)*sin ((j:ℝ)*θ)^2)*z^j := by rw [corr_real_formula r s h hr hr1]
  have H' : HasSum (fun j=>corr (realCoin r s h) j k*z^j)
      ((1-(2*s^2/d)/2)*(1-z)⁻¹ + ((2*s^2/d)/2)*((1-z*cos (2*θ))/(1-2*z*cos (2*θ)+z^2))) := by
    rw [funext he]
    exact H
  have hcos : cos (2*θ)=1-2*d := by dsimp [θ,d]; rw [cos_two_mul_eq_one_sub,theta_sin_sq hr hr1]
  have hden : 1-2*z*cos (2*θ)+z^2=denom r z k := by rw [hcos]; dsimp [d,denom]; ring
  rw [hden,hcos] at H'
  have e : (1-(2*s^2/d)/2)*(1-z)⁻¹ + ((2*s^2/d)/2)*((1-z*(1-2*d))/denom r z k)=
      (1/(1-z))*(1-2*s^2*z*(1+z)/denom r z k) := by
    have hZ := (sub_pos.mpr hz1).ne'
    have hD := (denom_pos hr hr1 hz hz1 k).ne'
    have hform : denom r z k=1-2*z*(1-2*d)+z^2 := by rw [←hden,hcos]
    rw [hform]
    field_simp [hd.ne',hZ,show 1-2*z*(1-2*d)+z^2≠0 by rw [←hform]; exact hD]
    ring
  rw [e] at H'; exact H'

theorem corr_average_GF (r s : ℝ) (h : r^2+s^2=1) (hr : 0≤r) (hr1 : r<1)
    (z : ℝ) (hz : 0≤z) (hz1 : z<1) :
    HasSum (fun j=>avR (corr (realCoin r s h) j)*z^j)
      ((1/(1-z))*(1-2*s^2*z/Real.sqrt (qpoly r z))) := by
  have H := av_tsum_geom (corr (realCoin r s h)) (corr_cont _) (corr_abs_real r s h hr hr1) z hz hz1
  simp_rw [(corr_GF_real r s h hr hr1 z hz hz1 _).tsum_eq] at H
  have hi : Continuous (fun k : ℝ=>1/denom r z k) := by
    apply continuous_const.div _ (fun k=>(denom_pos hr hr1 hz hz1 k).ne')
    unfold denom; fun_prop
  have he : avR (fun k=>1/(1-z)*(1-2*s^2*z*(1+z)/denom r z k))=
      (1/(1-z))*(1-2*s^2*z/Real.sqrt (qpoly r z)) := by
    have hfun : (fun k=>1/(1-z)*(1-2*s^2*z*(1+z)/denom r z k)) =
        fun k=>1/(1-z)*(1-(2*s^2*z*(1+z))*(1/denom r z k)) := by funext k; ring
    have hc : Continuous (fun k : ℝ=> (2*s^2*z*(1+z))*(1/denom r z k)) := continuous_const.mul hi
    rw [hfun,av_const_mul,av_sub (continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))) hc,av_const,av_const_mul,denom_average hr hr1 hz hz1]
    have hq := Real.sqrt_pos.2 (qpoly_pos hr hr1 hz hz1)
    field_simp [hq.ne',show 1+z≠0 by linarith,show 1-z≠0 by linarith]
    <;> ring
  rw [he] at H; exact H

theorem B_abs_real (r s : ℝ) (h : r^2+s^2=1) (hr : 0≤r) (hr1 : r<1) (n : ℕ) : |B (realCoin r s h) n|≤n := by
  rw [B_sum]
  calc |∑ j∈range n,avR (corr (realCoin r s h) j)|≤∑ j∈range n,|avR (corr (realCoin r s h) j)|:= Finset.abs_sum_le_sum_abs _ _
       _≤∑ j∈range n,(1:ℝ):=sum_le_sum (fun j _=>av_abs_le_one _ (corr_cont _ j) (corr_abs_real r s h hr hr1 j))
       _=_ := by simp

theorem sum_B_real (r s : ℝ) (h : r^2+s^2=1) (hr : 0≤r) (hr1 : r<1)
    (z : ℝ) (hz : 0≤z) (hz1 : z<1) :
    HasSum (fun n=>B (realCoin r s h) n*z^n)
      (z/(1-z)^2*(1-2*s^2*z/Real.sqrt (qpoly r z))) := by
  let C := realCoin r s h
  let f := fun n : ℕ=>B C n*z^n
  have hnorm : ‖z‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hz]
  have hf : Summable f := by
    apply Summable.of_norm_bounded (by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm)
    intro n; simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    exact mul_le_mul_of_nonneg_right (B_abs_real r s h hr hr1 n) (pow_nonneg hz _)
  have hC := corr_average_GF r s h hr hr1 z hz hz1
  have hshift : (∑' n,f (n+1))=z*(∑' n,f n)+z*((1/(1-z))*(1-2*s^2*z/Real.sqrt (qpoly r z))) := by
    have he (n : ℕ) : f (n+1)=z*f n+z*(avR (corr C n)*z^n) := by unfold f; rw [B_step,pow_succ]; ring
    simp_rw [he]
    rw [((hf.mul_left z).tsum_add (hC.summable.mul_left z)),tsum_mul_left,tsum_mul_left,hC.tsum_eq]
  have H := hf.tsum_eq_zero_add
  have h0 : f 0=0 := by simp [f,B,K_zero]
  rw [h0,zero_add,hshift] at H
  have e : (∑' n,f n)=z/(1-z)^2*(1-2*s^2*z/Real.sqrt (qpoly r z)) := by
    have hn : 1-z≠0 := by linarith
    apply mul_right_cancel₀ hn
    calc (∑' n,f n)*(1-z)=z*((1/(1-z))*(1-2*s^2*z/Real.sqrt (qpoly r z))) := by linarith
         _=_ := by field_simp <;> ring
  rw [←e]; exact hf.hasSum

theorem sum_A_real (r s : ℝ) (h : r^2+s^2=1) (hr : 0≤r) (hr1 : r<1)
    (z : ℝ) (hz : 0≤z) (hz1 : z<1) :
    HasSum (fun n=>A (realCoin r s h) n*z^n)
      (z/(1-z)^2*(1-2*s^2/Real.sqrt (qpoly r z))) := by
  by_cases hz0 : z=0
  · subst z
    have he : (fun n : ℕ=>A (realCoin r s h) n*(0:ℝ)^n)=0 := by
      funext n; cases n <;> simp [A,K_zero]
    rw [he]; simp only [zero_div,zero_mul]; exact hasSum_zero
  have H := sum_B_real r s h hr hr1 z hz hz1
  let C := realCoin r s h
  let b := fun n : ℕ=>B C n*z^n
  have hshift : Summable (fun n=>b (n+1)) := (summable_nat_add_iff 1).2 H.summable
  have hb0 : b 0=0 := by simp [b,B,K_zero]
  have hb := H.summable.tsum_eq_zero_add
  change (∑' n,b n)=b 0+∑' n,b (n+1) at hb
  rw [hb0,zero_add] at hb
  have hb' : (∑' n,b (n+1))=z/(1-z)^2*(1-2*s^2*z/Real.sqrt (qpoly r z)) := by rw [←hb]; exact H.tsum_eq
  have he (n : ℕ) : A C n*z^n=z⁻¹*b (n+1)-z^n := by
    unfold b; rw [recurrence,pow_succ]; field_simp; ring
  change HasSum (fun n=>A C n*z^n) _
  rw [funext he]
  have hh := (hshift.hasSum.mul_left z⁻¹).sub (hasSum_geometric_of_lt_one hz hz1)
  rw [hb'] at hh
  have Hval : z⁻¹*(z/(1-z)^2*(1-2*s^2*z/Real.sqrt (qpoly r z)))-(1-z)⁻¹ =
      z/(1-z)^2*(1-2*s^2/Real.sqrt (qpoly r z)) := by
    field_simp [hz0,show 1-z≠0 by linarith,(Real.sqrt_pos.2 (qpoly_pos hr hr1 hz hz1)).ne'] <;> ring
  rw [←Hval]
  exact hh
end KNS
