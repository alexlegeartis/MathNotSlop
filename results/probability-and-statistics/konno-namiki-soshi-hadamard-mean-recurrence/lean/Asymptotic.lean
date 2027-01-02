import Average
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Filter Finset Matrix MeasureTheory Set Real Function
open scoped Classical ComplexConjugate BigOperators Matrix Interval Topology
namespace KNS

-- Classical nondegenerate oscillatory integral consequence of van der Corput.
-- Tao 247B lecture notes 8, pp4–5 Lemmas 2.3/2.5: on intervals where
-- |φ'| is separated from zero, or |φ''| is separated from zero. A finite
-- cover and partial integration for the smooth amplitude give this form.
def NondegenerateOscillation : Prop :=
  ∀ (φ a : ℝ→ℝ) (l u : ℝ),l<u → ContDiff ℝ 2 φ → ContDiff ℝ 1 a →
    (∀ x∈Icc l u,_root_.deriv φ x≠0 ∨ _root_.deriv (_root_.deriv φ) x≠0) →
    ∃ C>0,∀ t≥1,|(∫ k in l..u,a k*sin (t*φ k))|≤C/Real.sqrt t

def radicand (r k : ℝ) : ℝ := 1-r^2*sin k^2

theorem radicand_pos {r : ℝ} (hr : 0<r) (hr1 : r<1) (k : ℝ) : 0<radicand r k := by
  have hs : sin k^2≤1 := (sq_le_one_iff_abs_le_one _).2 (abs_sin_le_one _)
  unfold radicand
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg r),show r^2<1 by nlinarith]

theorem inner_bound {r : ℝ} (hr : 0<r) (hr1 : r<1) (k : ℝ) : -1<r*sin k ∧ r*sin k<1 := by
  have hs := sin_le_one k
  have hs' := neg_one_le_sin k
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs hr.le,mul_le_mul_of_nonneg_left hs' hr.le]

theorem theta_diff {r : ℝ} (hr : 0<r) (hr1 : r<1) (k : ℝ) :
    HasDerivAt (theta r) (-r*cos k/Real.sqrt (radicand r k)) k := by
  have h := inner_bound hr hr1 k
  have H := (Real.hasDerivAt_arccos (ne_of_gt h.1) (ne_of_lt h.2)).comp k ((Real.hasDerivAt_sin k).const_mul r)
  change HasDerivAt (theta r) _ k at H
  convert H using 1
  unfold radicand
  rw [mul_pow]
  ring

theorem theta_deriv {r : ℝ} (hr : 0<r) (hr1 : r<1) (k : ℝ) :
    _root_.deriv (theta r) k= -r*cos k/Real.sqrt (radicand r k) := (theta_diff hr hr1 k).deriv

theorem radicand_diff (r k : ℝ) : HasDerivAt (radicand r) (-2*r^2*sin k*cos k) k := by
  have H := (((Real.hasDerivAt_sin k).pow 2).const_mul (r^2)).const_sub 1
  have H' : HasDerivAt (radicand r) (-(r^2*((2:ℝ)*sin k^(2-1:ℕ)*cos k))) k := H
  have he : -(r^2*((2:ℝ)*sin k^(2-1:ℕ)*cos k)) = -2*r^2*sin k*cos k := by norm_num <;> ring
  rw [←he]; exact H'

theorem theta_deriv_diff {r : ℝ} (hr : 0<r) (hr1 : r<1) (k : ℝ) :
    HasDerivAt (_root_.deriv (theta r)) (r*(1-r^2)*sin k/(Real.sqrt (radicand r k))^3) k := by
  rw [show _root_.deriv (theta r) = (fun t => -r*cos t/Real.sqrt (radicand r t)) from
    funext (theta_deriv hr hr1)]
  have hd := radicand_pos hr hr1 k
  let D := Real.sqrt (radicand r k)
  have hp : 0 < D := Real.sqrt_pos.2 hd
  have hs : HasDerivAt (fun t => Real.sqrt (radicand r t))
      (1/(2*D)*(-2*r^2*sin k*cos k)) k :=
    (Real.hasDerivAt_sqrt hd.ne').comp k (radicand_diff r k)
  have hn := (Real.hasDerivAt_cos k).const_mul (-r)
  have hh : D^2-r^2*cos k^2 = 1-r^2 := by
    rw [show D^2 = radicand r k from Real.sq_sqrt hd.le]
    unfold radicand
    linear_combination -r^2 * Real.sin_sq_add_cos_sq k
  have he : r*(1-r^2)*sin k/D^3 =
      ((-r)*(-sin k)*D - (-r*cos k)*(1/(2*D)*(-2*r^2*sin k*cos k)))/D^2 := by
    rw [← hh]
    field_simp [hp.ne'] <;> ring
  change HasDerivAt _ (r*(1-r^2)*sin k/D^3) k
  rw [he]
  exact hn.div hs hp.ne'

theorem theta_nondeg {r : ℝ} (hr : 0<r) (hr1 : r<1) (k : ℝ) :
    _root_.deriv (theta r) k≠0 ∨ _root_.deriv (_root_.deriv (theta r)) k≠0 := by
  rw [theta_deriv hr hr1,(theta_deriv_diff hr hr1 k).deriv]
  have hp := Real.sqrt_pos.2 (radicand_pos hr hr1 k)
  by_cases h : cos k=0
  · right
    have hs : sin k≠0 := by intro hs; have H := sin_sq_add_cos_sq k; rw [h,hs] at H; norm_num at H
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hr.ne' (by nlinarith : 1-r^2≠0)) hs) (pow_ne_zero _ hp.ne')
  · left; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr.ne') h) hp.ne'

theorem theta_smooth {r : ℝ} (hr : 0<r) (hr1 : r<1) {n : WithTop ℕ∞} : ContDiff ℝ n (theta r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h := inner_bound hr hr1 x
  exact (Real.contDiffAt_arccos (ne_of_gt h.1) (ne_of_lt h.2)).comp x ((contDiff_const.mul Real.contDiff_sin).contDiffAt)

def amp (r s k : ℝ) : ℝ := s^2/(2*sin (theta r k)^3)

theorem amp_smooth {r s : ℝ} (hr : 0<r) (hr1 : r<1) : ContDiff ℝ 1 (amp r s) := by
  unfold amp
  exact contDiff_const.div (contDiff_const.mul ((Real.contDiff_sin.comp (theta_smooth hr hr1)).pow 3))
    (fun k=>mul_ne_zero (by norm_num) (pow_ne_zero _ (theta_sin_ne hr.le hr1 k)))

theorem rho_avg (r s : ℝ) (hs : 0<s) (h : r^2+s^2=1) (hr : 0<r) (hr1 : r<1) :
    avR (fun k=>s^2/(radicand r k))=s := by
  let a := 1-r^2/2
  let b := r^2/2
  have hb : 0≤b := by dsimp [b]; positivity
  have hab : |b|<a := by rw [abs_of_nonneg hb]; dsimp [a,b]; nlinarith
  have e (k : ℝ) : radicand r k=a+b*cos (2*k) := by unfold radicand a b; rw [cos_two_mul_eq_one_sub]; ring
  have he : (fun k=>s^2/(radicand r k))=(fun k=>s^2*(1/(a+b*cos (2*k)))) := by funext k; rw [e]; ring
  rw [he,av_const_mul,reciprocal_double a b hab]
  have e' : a^2-b^2=s^2 := by dsimp [a,b]; nlinarith
  rw [e',Real.sqrt_sq hs.le]
  field_simp

theorem B_osc (r s : ℝ) (hs : 0<s) (h : r^2+s^2=1) (hr : 0<r) (hr1 : r<1) (n : ℕ) :
    B (realCoin r s h) n=(1-s)*(n:ℝ)+s/2+
      avR (fun k=>amp r s k*sin ((2*(n:ℝ)-1)*theta r k)) := by
  let C := realCoin r s h
  have H (k : ℝ) : (∑ j∈range n,corr C j k)=(1-s^2/radicand r k)*(n:ℝ)+s^2/(2*radicand r k)+amp r s k*sin ((2*(n:ℝ)-1)*theta r k) := by
    dsimp [C]
    simp_rw [corr_real_formula r s h hr.le hr1]
    let θ := theta r k
    let d := radicand r k
    have hd := radicand_pos hr hr1 k
    have ht : sin θ≠0 := theta_sin_ne hr.le hr1 k
    have hsin : sin θ^2=d := theta_sin_sq hr.le hr1 k
    have he (j : ℕ) : 1-(2*s^2/d)*sin ((j:ℝ)*θ)^2=(1-s^2/d)+(s^2/d)*cos (2*(j:ℝ)*θ) := by
      rw [show 2*(j:ℝ)*θ=2*((j:ℝ)*θ) by ring,cos_two_mul_eq_one_sub]; ring
    change (∑ j∈range n,(1-(2*s^2/d)*sin ((j:ℝ)*θ)^2))=_
    simp_rw [he]
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
    have hc := ScalarWalk.finite_cos θ n
    have hc' : (∑ j∈range n,cos (2*(j:ℝ)*θ))=(sin ((2*(n:ℝ)-1)*θ)+sin θ)/(2*sin θ) := (eq_div_iff (mul_ne_zero (by norm_num) ht)).2 (by linarith)
    rw [hc']; unfold amp; change _=(1-s^2/d)*(n:ℝ)+s^2/(2*d)+s^2/(2*sin θ^3)*sin ((2*(n:ℝ)-1)*θ)
    rw [←hsin]; field_simp [ht] <;> ring
  have hsum : B C n=avR (fun k=>∑ j∈range n,corr C j k) := by
    rw [B_sum]; unfold avR
    rw [intervalIntegral.integral_finsetSum (fun j _=>(corr_cont C j).intervalIntegrable _ _),Finset.sum_div]
  rw [hsum]
  simp_rw [H]
  have hc : Continuous (fun k : ℝ=>s^2/radicand r k) := continuous_const.div (by unfold radicand; fun_prop) (fun k=>(radicand_pos hr hr1 k).ne')
  have hc2 : Continuous (fun k : ℝ=>amp r s k*sin ((2*(n:ℝ)-1)*theta r k)) :=
    (amp_smooth (s:=s) hr hr1).continuous.mul (Real.continuous_sin.comp (continuous_const.mul (theta_smooth (n:=1) hr hr1).continuous))
  have he (k : ℝ) : s^2/(2*radicand r k)=(s^2/radicand r k)*(1/2) := by ring
  simp_rw [he]
  have hdiff : Continuous (fun k : ℝ=>1-s^2/radicand r k) := continuous_const.sub hc
  have hfirst : Continuous (fun k : ℝ=>(1-s^2/radicand r k)*(n:ℝ)) := hdiff.mul continuous_const
  have hsecond : Continuous (fun k : ℝ=>(s^2/radicand r k)*(1/2)) := hc.mul continuous_const
  have hsum' : Continuous (fun k : ℝ=>(1-s^2/radicand r k)*(n:ℝ)+(s^2/radicand r k)*(1/2)) := hfirst.add hsecond
  rw [av_add hsum' hc2,av_add hfirst hsecond,av_mul_const,av_mul_const,av_sub (continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))) hc,av_const,rho_avg r s hs h hr hr1]
  ring

theorem B_asymptotic (SP : NondegenerateOscillation) (r s : ℝ) (hs : 0<s) (h : r^2+s^2=1)
    (hr : 0<r) (hr1 : r<1) : ∃ K>0,∀ n : ℕ,1≤n →
    |B (realCoin r s h) n-((1-s)*(n:ℝ)+s/2)|≤K/Real.sqrt n := by
  obtain ⟨K,hK,hb⟩ := SP (theta r) (amp r s) 0 (2*Real.pi) period_pos (theta_smooth hr hr1)
    (amp_smooth hr hr1) (fun x _=>theta_nondeg hr hr1 x)
  refine ⟨K/(2*Real.pi),div_pos hK period_pos,?_⟩
  intro n hn
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  rw [B_osc r s hs h hr hr1,add_sub_cancel_left]
  unfold avR
  rw [abs_div,abs_of_pos (show (0:ℝ)<2*Real.pi from period_pos)]
  have hsqrt : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hc : K/Real.sqrt (2*(n:ℝ)-1)≤K/Real.sqrt (n:ℝ) :=
    div_le_div_of_nonneg_left hK.le hsqrt (Real.sqrt_le_sqrt (by linarith))
  calc
    _ ≤ (K/Real.sqrt (n:ℝ))/(2*Real.pi) := div_le_div_of_nonneg_right ((hb (2*(n:ℝ)-1) (by linarith)).trans hc) (show (0:ℝ)≤2*Real.pi from period_pos.le)
    _ = _ := by ring

theorem A_asymptotic (SP : NondegenerateOscillation) (r s : ℝ) (hs : 0<s) (h : r^2+s^2=1)
    (hr : 0<r) (hr1 : r<1) : ∃ K>0,∀ n : ℕ,1≤n →
    |A (realCoin r s h) n-((1-s)*(n:ℝ)-s/2)|≤K/Real.sqrt n := by
  obtain ⟨K,hK,hb⟩ := B_asymptotic SP r s hs h hr hr1
  refine ⟨K,hK,?_⟩
  intro n hn
  have H := hb (n+1) (by omega)
  rw [recurrence,Nat.cast_succ,show (1+A (realCoin r s h) n)-((1-s)*((n:ℝ)+1)+s/2)=A (realCoin r s h) n-((1-s)*(n:ℝ)-s/2) by ring] at H
  exact H.trans (div_le_div_of_nonneg_left hK.le (Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))) (Real.sqrt_le_sqrt (by linarith)))
end KNS
