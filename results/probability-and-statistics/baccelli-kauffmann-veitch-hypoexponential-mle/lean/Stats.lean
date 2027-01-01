import Law
import TwoStage
import Derivatives
import GammaTwo
import Fisher
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open Set Filter Topology MeasureTheory
namespace BKV
noncomputable section
variable (μ : Measure (Sample 1)) [IsProbabilityMeasure μ]
def trueTie (g : ℝ) : Param 1 := (g,fun _ => 1/g)
lemma trueTie_finite {g : ℝ} (hg : 0<g) : FiniteRates (trueTie g) := by
  refine ⟨⟨hg,fun _ _ _ => le_rfl,fun _ => ⟨(one_div_pos.mpr hg).le,?_⟩⟩,fun _=>one_div_pos.mpr hg⟩
  change g*(1/g)≤1
  rw [mul_one_div,div_self hg.ne']
lemma tie_density (hμ : UnitExpLaw μ) {g x : ℝ} (hg : 0<g) (hx : 0<x) :
    density μ (trueTie g) x=g^2*x*Real.exp (-(g*x)) := by
  rw [trueTie,density_two hμ hg le_rfl hx,if_pos rfl]
  congr 1 <;> ring
lemma tie_power_weight (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (j : ℕ) :
    (fun x : ℝ => density μ (trueTie g) x*x^j) =
      (Ioi (0:ℝ)).indicator (fun x => x^j*(g^2*x*Real.exp (-(g*x)))) := by
  funext x
  by_cases hx : 0<x
  · rw [tie_density μ hμ hg hx,Set.indicator_of_mem (show x∈Ioi (0:ℝ) from hx)]
    ring
  · rw [density_zero μ (le_of_not_gt hx),Set.indicator_of_notMem (show x∉Ioi (0:ℝ) from hx),zero_mul]
lemma tie_power_integrable (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (j : ℕ) :
    Integrable (fun x=>x^j) (obsLaw μ (trueTie g)) := by
  rw [obs_integrable_iff μ hμ (trueTie_finite hg).1,tie_power_weight μ hμ hg j,
    integrable_indicator_iff measurableSet_Ioi]
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=((j+1:ℕ):ℝ)) (b:=g)
    (by linarith [Nat.cast_nonneg (α:=ℝ) (j+1)]) zero_lt_one hg
  have H' := H.const_mul (g^2)
  have E : (fun x : ℝ => x^j*(g^2*x*Real.exp (-(g*x)))) =
      (fun x : ℝ => g^2*(x^((j+1:ℕ):ℝ)*Real.exp (-g*x^(1:ℝ)))) := by
    funext x
    simp only [Real.rpow_one,Real.rpow_natCast,pow_succ]
    ring
  rw [E]
  exact H' 
lemma tie_moment (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (j : ℕ) :
    (∫ x,x^j ∂obsLaw μ (trueTie g))=((j+1).factorial:ℝ)/g^j := by
  rw [obs_integral μ hμ (trueTie_finite hg).1,tie_power_weight μ hμ hg j,integral_indicator measurableSet_Ioi]
  · exact gamma_two_moment hg j
lemma tie_poly_integrable (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (hM : ModelFacts μ)
    (a b c d e : ℝ) : Integrable (fun x=>a+b*x+c*x^2+d*x^3+e*x^4) (obsLaw μ (trueTie g)) := by
  letI : IsProbabilityMeasure (obsLaw μ (trueTie g)) := hM.prob _ (trueTie_finite hg).1
  have h1 := (tie_power_integrable μ hμ hg 1).const_mul b
  simp only [pow_one] at h1
  exact ((((integrable_const a).add h1).add ((tie_power_integrable μ hμ hg 2).const_mul c)).add
    ((tie_power_integrable μ hμ hg 3).const_mul d)).add ((tie_power_integrable μ hμ hg 4).const_mul e)
lemma tie_poly_moment (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (hM : ModelFacts μ)
    (a b c d e : ℝ) : (∫ x,a+b*x+c*x^2+d*x^3+e*x^4 ∂obsLaw μ (trueTie g)) =
      a+b*(2/g)+c*(6/g^2)+d*(24/g^3)+e*(120/g^4) := by
  letI : IsProbabilityMeasure (obsLaw μ (trueTie g)) := hM.prob _ (trueTie_finite hg).1
  have h1 := (tie_power_integrable μ hμ hg 1).const_mul b
  simp only [pow_one] at h1
  have h2 := (tie_power_integrable μ hμ hg 2).const_mul c
  have h3 := (tie_power_integrable μ hμ hg 3).const_mul d
  have h4 := (tie_power_integrable μ hμ hg 4).const_mul e
  have h0 := integrable_const (μ:=obsLaw μ (trueTie g)) a
  have H0 := integral_add h0 h1
  have H1 := integral_add (h0.add h1) h2
  have H2 := integral_add ((h0.add h1).add h2) h3
  have H3 := integral_add (((h0.add h1).add h2).add h3) h4
  simp only [Pi.add_apply] at H0 H1 H2 H3
  rw [H3,H2,H1,H0]
  simp only [Pi.add_apply,integral_const,probReal_univ,one_smul,integral_const_mul]
  rw [integral_const_mul b (fun x : ℝ=>x)]
  rw [show (∫ x,x ∂obsLaw μ (trueTie g))=(∫ x,x^1 ∂obsLaw μ (trueTie g)) by simp]
  rw [tie_moment μ hμ hg 1,tie_moment μ hμ hg 2,tie_moment μ hμ hg 3,tie_moment μ hμ hg 4]
  norm_num [Nat.factorial]
def efficient (g x : ℝ) := scoreH g x+scoreR g x/g
lemma efficient_poly {g : ℝ} (hg : 0<g) (x : ℝ) :
    efficient g x=1/g^2-x/g+x^2/6 := by
  unfold efficient scoreR scoreH
  field_simp [hg.ne'] <;> ring
lemma efficient_integrable (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (hM : ModelFacts μ) :
    Integrable (efficient g) (obsLaw μ (trueTie g)) := by
  convert tie_poly_integrable μ hμ hg hM (1/g^2) (-1/g) (1/6) 0 0 using 1
  funext x
  rw [efficient_poly hg]
  ring
lemma efficient_moments (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (hM : ModelFacts μ) :
    (∫ x,efficient g x ∂obsLaw μ (trueTie g))=0 ∧
    (∫ x,(efficient g x)^2 ∂obsLaw μ (trueTie g))=1/(3*g^4) ∧
      Integrable (fun x=>(efficient g x)^2) (obsLaw μ (trueTie g)) := by
  have H1 : efficient g=(fun x=>1/g^2+(-1/g)*x+(1/6)*x^2+0*x^3+0*x^4) := by
    funext x; rw [efficient_poly hg]; ring
  have H2 : (fun x=>(efficient g x)^2)=(fun x=>1/g^4+(-2/g^3)*x+(4/(3*g^2))*x^2+(-1/(3*g))*x^3+(1/36)*x^4) := by
    funext x; rw [efficient_poly hg]; field_simp [hg.ne'] <;> ring
  refine ⟨?_,?_,?_⟩
  · rw [H1,tie_poly_moment μ hμ hg hM]
    field_simp [hg.ne'] <;> ring
  · rw [H2,tie_poly_moment μ hμ hg hM]
    field_simp [hg.ne'] <;> ring
  · rw [H2]; exact tie_poly_integrable μ hμ hg hM _ _ _ _ _
end
end BKV
