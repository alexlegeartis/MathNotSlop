import MeasureSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
open Real
namespace BesselBound
lemma lower {x : ℝ} (hx : 0 ≤ x) : 1 + x^2/2 ≤ cosh x := by
  have H := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 2)
    (fun n _ => div_nonneg (pow_nonneg hx _) (by positivity))
  rw [←Real.cosh_eq_tsum] at H
  norm_num [Finset.sum_range_succ] at H
  exact H
lemma bound {t ν L y : ℝ} (ht : 1 ≤ t) (hn : 0 ≤ ν) (hl : ν ≤ L) (hy : 0 ≤ y) :
    exp t * (exp (-t * cosh (y / √t)) * cosh (ν * (y / √t))) ≤
      exp (-(y^2)/2 + L*y) := by
  have h0 : 0 < t := by linarith
  have hs : 1 ≤ √t := by simpa using Real.sqrt_le_sqrt ht
  have hx : 0 ≤ y / √t := by positivity
  have hx' : y / √t ≤ y := div_le_self hy hs
  have hu : cosh (ν*(y/√t)) ≤ exp (L*y) := by
    have h := mul_le_mul hl hx' hx (hn.trans hl)
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr h, Real.exp_le_exp.mpr (show -(ν*(y/√t)) ≤ L*y by
      linarith [mul_nonneg hn hx])]
  have hsq : t * (y / √t)^2 = y^2 := by
    rw [div_pow, Real.sq_sqrt h0.le]
    field_simp
  rw [← mul_assoc, ← exp_add, exp_add (-(y^2)/2)]
  apply mul_le_mul _ hu (Real.cosh_pos _).le (exp_pos _).le
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (lower hx) h0.le]
end BesselBound
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace StudentMix

-- Rescaled DLMF 10.32.9 integral. For t>0 this equals
-- exp(t)*sqrt(t)*K_ν(t), by y=sqrt(t)*v.
def integrand (ν t y:ℝ):ℝ :=
  Real.exp (-t*(Real.cosh (y/Real.sqrt t)-1))*Real.cosh (ν*(y/Real.sqrt t))
def RInt (ν t:ℝ):ℝ := ∫ y in Ioi (0:ℝ),integrand ν t y

lemma integrand_nonneg (ν t y:ℝ) : 0 ≤ integrand ν t y :=
  mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
lemma RInt_nonneg (ν t:ℝ):0≤RInt ν t:=integral_nonneg (integrand_nonneg ν t)

lemma integrand_measurable (t:ℝ):Measurable (fun z:ℝ×ℝ=>integrand z.1 t z.2):=by
  unfold integrand
  exact (show Continuous (fun z:ℝ×ℝ=>Real.exp (-t*(Real.cosh (z.2/Real.sqrt t)-1))*Real.cosh (z.1*(z.2/Real.sqrt t))) by fun_prop).measurable

lemma RInt_measurable (t:ℝ):Measurable (fun ν=>RInt ν t):=by
  unfold RInt
  exact (integrand_measurable t).stronglyMeasurable.integral_prod_right'.measurable

lemma integrand_upper {ν t L y:ℝ} (ht:1≤t) (hn:0≤ν) (hl:ν≤L) (hy:0≤y):
    integrand ν t y≤Real.exp (-(y^2)/2+L*y):=by
  unfold integrand
  rw [show -t*(Real.cosh (y/√t)-1)=t + -t*Real.cosh (y/√t) by ring,Real.exp_add,mul_assoc]
  exact BesselBound.bound ht hn hl hy

def majorant (L y:ℝ):ℝ := Real.exp (L^2)*Real.exp (-(1/4:ℝ)*y^2)
lemma majorant_nonneg (L y:ℝ):0≤majorant L y:=by unfold majorant; positivity
lemma majorant_integrable (L:ℝ):Integrable (majorant L):=by
  exact (integrable_exp_neg_mul_sq (show (0:ℝ)<1/4 by norm_num)).const_mul _
lemma exp_bound_majorant (L y:ℝ):Real.exp (-(y^2)/2+L*y)≤majorant L y:=by
  unfold majorant
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (y/2-L)]
lemma RInt_bound {ν t L:ℝ} (ht:1≤t) (hn:0≤ν) (hl:ν≤L):
    RInt ν t≤∫ y in Ioi (0:ℝ),majorant L y:=by
  have Hmeas:Measurable (integrand ν t):=by
    unfold integrand; exact (show Continuous (fun y=>Real.exp (-t*(Real.cosh (y/Real.sqrt t)-1))*Real.cosh (ν*(y/Real.sqrt t))) by fun_prop).measurable
  have Hbound:∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),‖integrand ν t y‖≤majorant L y:=by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply ae_of_all
    intro y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (integrand_nonneg ν t y)]
    exact (integrand_upper ht hn hl hy.le).trans (exp_bound_majorant L y)
  exact integral_mono_ae (((majorant_integrable L).restrict).mono' Hmeas.aestronglyMeasurable Hbound)
    (majorant_integrable L).restrict (Hbound.mono (fun y h=> (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)))

-- Continuous extension at order zero using Γ(x+1)=xΓ(x).
def coef (ν:ℝ):ℝ := (2:ℝ)^(1-max ν 0)*max ν 0 / Real.Gamma (max ν 0+1)
lemma coef_nonneg (ν:ℝ):0≤coef ν:=by
  unfold coef
  have h:0≤max ν 0:=le_max_right _ _
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) h) (Real.Gamma_pos_of_pos (by linarith)).le
lemma coef_pos {ν:ℝ} (h:0<ν):0<coef ν:=by
  unfold coef; rw [max_eq_left h.le]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) h) (Real.Gamma_pos_of_pos (by linarith))
lemma coef_eq {ν:ℝ} (h:0<ν):coef ν=(2:ℝ)^(1-ν)/Real.Gamma ν:=by
  unfold coef
  rw [max_eq_left h.le,Real.Gamma_add_one h.ne']
  field_simp [h.ne',(Real.Gamma_pos_of_pos h).ne']
lemma coef_cont:Continuous coef:=by
  have H:Continuous (fun x:ℝ=>max x 0):=continuous_id.max continuous_const
  have HG:Continuous (fun ν:ℝ=>Real.Gamma (max ν 0+1)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    have Hpos:0<max x 0+1:=by linarith [le_max_right x 0]
    have Hd:DifferentiableAt ℝ Real.Gamma (max x 0+1):=Real.differentiableAt_Gamma (fun n=>by
      have hh:0≤(n:ℝ):=by positivity
      linarith)
    have Hc:ContinuousAt (fun ν:ℝ=>max ν 0+1) x:=(H.add continuous_const).continuousAt
    exact ContinuousAt.comp' (f:=fun ν:ℝ=>max ν 0+1) (g:=Real.Gamma) (x:=x) Hd.continuousAt Hc
  unfold coef
  apply Continuous.div
  · exact ((Real.continuous_const_rpow (by norm_num : (2:ℝ)≠0)).comp (continuous_const.sub H)).mul H
  · exact HG
  · intro x
    exact (Real.Gamma_pos_of_pos (by linarith [le_max_right x 0])).ne'

def own (ν t:ℝ):ℝ := coef ν*RInt ν t
def base (ν:ℝ) (n:ℕ):ℝ := own ν (time n)
def lead (ν:ℝ):ℝ := coef ν*Real.sqrt (Real.pi/2)

-- Standard normalized Student characteristic function, using the
-- rescaled integral above; ν≤0 is irrelevant and assigned value zero.
def k (ν t:ℝ):ℝ :=
  if 0<t then Real.exp (-t)*t^(ν-1/2)*own ν t else if 0<ν then 1 else 0
lemma k_posarg {ν t:ℝ} (ht:0<t):
    k ν t=Real.exp (-t)*t^(ν-1/2)*own ν t:=by simp [k,ht]
lemma k_nonneg (ν t:ℝ):0≤k ν t:=by
  by_cases ht:0<t
  · rw [k_posarg ht]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
      (mul_nonneg (coef_nonneg ν) (RInt_nonneg ν t))
  · simp only [k,if_neg ht]; split <;> norm_num
lemma k_measurable (t:ℝ):Measurable (fun ν=>k ν t):=by
  by_cases ht:0<t
  · simp only [k,if_pos ht,own]
    exact (measurable_const.mul (((Real.continuous_const_rpow ht.ne').comp (continuous_id.sub continuous_const)).measurable)).mul
      (coef_cont.measurable.mul (RInt_measurable t))
  · simp only [k,if_neg ht]
    exact measurable_const.piecewise measurableSet_Ioi measurable_const

lemma base_bounded (L:ℝ) (hL:0<L):∃ C:ℝ,0≤C∧∀ x∈Ioc 0 L,∀ n,base x n≤C:=by
  obtain ⟨x,hx,hxmax⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) L).Nonempty from ⟨0,le_rfl,hL.le⟩) coef_cont.continuousOn
  let C:=coef x*(∫ y in Ioi (0:ℝ),majorant L y)
  have HI:0≤∫ y in Ioi (0:ℝ),majorant L y:=integral_nonneg (majorant_nonneg L)
  refine ⟨C,mul_nonneg (coef_nonneg x) HI,?_⟩
  intro ν hν n
  unfold base own C
  have Hcoef:coef ν≤coef x:=hxmax ⟨hν.1.le,hν.2⟩
  exact mul_le_mul Hcoef (RInt_bound (one_le_time n) hν.1.le hν.2) (RInt_nonneg ν _) (coef_nonneg x)

-- DLMF 10.40.2, ordinary Poincaré expansion of the normalized K function,
-- sampled along a positive rescaled integer sequence. Leading coefficient is exact.
def LargePrior : Prop :=
  ∀ ν:ℝ,0<ν→∀ a:ℝ,0<a→∃ e:Expansion (fun n=>own ν (a*time n)),e.coefficient 0=lead ν

def actualKernel (h:LargePrior):KernelData where
  k:=base
  D:=lead
  nonneg:=fun ν n=>mul_nonneg (coef_nonneg ν) (RInt_nonneg ν _)
  measurable:=fun n=>coef_cont.measurable.mul (RInt_measurable (time n))
  Dpos:=fun ν hn=>mul_pos (coef_pos hn) (Real.sqrt_pos.mpr (by positivity))
  lead:=by
    intro ν hn
    obtain ⟨e,he⟩:=h ν hn 1 zero_lt_one
    have hlim:=e.head
    rw [he] at hlim
    change Tendsto (fun n=>own ν (time n)) atTop (𝓝 (lead ν))
    simpa only [one_mul] using hlim
  expand:=by
    intro ν hn
    obtain ⟨e,_⟩:=h ν hn 1 zero_lt_one
    exact ⟨e.congr (by funext n; simp [base])⟩
  bounded:=base_bounded

end StudentMix
