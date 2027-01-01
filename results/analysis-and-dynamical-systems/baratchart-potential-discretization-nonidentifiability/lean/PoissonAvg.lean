import AreaLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open Set Filter MeasureTheory Metric Function
namespace Baratchart
noncomputable section
variable {n : ℕ}

lemma avgMeas (p : SurfacePrior n) : Measurable (poissonDensity n) := by
  letI : IsFiniteMeasure (rhoD n) := prob_finite (rhoD_prob p)
  have h : Measurable (uncurry (poisson n (1/2))) := by
    unfold uncurry poisson
    fun_prop
  exact h.stronglyMeasurable.integral_prod_left.measurable

lemma avgInt (hn : 2 ≤ n) (p : SurfacePrior n) (g : E n → ℝ)
    (hg : ContinuousOn g (S n (1/2))) :
    Integrable (uncurry fun y z => poisson n (1/2) y z * g z)
      ((rhoD n).prod (sigma n (1/2))) := by
  letI : IsFiniteMeasure (rhoD n) := prob_finite (rhoD_prob p)
  letI : IsFiniteMeasure (sigma n (1/2)) := prob_finite (sigma_prob p (by norm_num))
  have hd : ∀ᵐ y ∂rhoD n, y ∈ D n := rhoD_carried n
  have hs : ∀ᵐ z ∂sigma n (1/2), z ∈ S n (1/2) := sigma_carried n _
  have hc := (D_compact n).prod (S_compact n (1/2))
  have ha : ∀ᵐ u ∂(rhoD n).prod (sigma n (1/2)), u ∈ D n ×ˢ S n (1/2) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hc.measurableSet).mpr
      (hd.mono fun y hy => hs.mono fun z hz => ⟨hy,hz⟩)
  have hp : ContinuousOn (uncurry (poisson n (1/2))) (D n ×ˢ S n (1/2)) := by
    unfold uncurry poisson
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro u hu
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro e
    have H := D_norm hn hu.1
    have Z := mem_S.mp hu.2
    rw [e] at Z
    linarith
  have H : IntegrableOn (uncurry fun y z => poisson n (1/2) y z * g z)
      (D n ×ˢ S n (1/2)) ((rhoD n).prod (sigma n (1/2))) :=
    (hp.mul (hg.comp continuous_snd.continuousOn (fun u hu => hu.2))).integrableOn_compact hc
  unfold IntegrableOn at H
  rwa [Measure.restrict_eq_self_of_ae_mem ha] at H

lemma avgMass (hn : 2 ≤ n) (p : SurfacePrior n) (q : PoissonPrior n) :
    Integrable (poissonDensity n) (sigma n (1/2)) ∧
    (∫ z, poissonDensity n z ∂sigma n (1/2)) = 1 := by
  letI : IsProbabilityMeasure (rhoD n) := ⟨rhoD_prob p⟩
  letI : IsFiniteMeasure (sigma n (1/2)) := prob_finite (sigma_prob p (by norm_num))
  have h : Integrable (uncurry (poisson n (1/2))) ((rhoD n).prod (sigma n (1/2))) := by
    simpa only [mul_one] using avgInt hn p (fun _ => 1) continuousOn_const
  refine ⟨h.integral_prod_right,?_⟩
  unfold poissonDensity
  rw [← integral_integral_swap h]
  have hd : ∀ᵐ y ∂rhoD n, y ∈ D n := rhoD_carried n
  calc
    _ = ∫ _ : E n, (1:ℝ) ∂rhoD n := integral_congr_ae (hd.mono fun y hy =>
      (q.mass _ (by norm_num) y ((D_norm hn hy).trans_lt (by norm_num))).2)
    _ = 1 := by simp

lemma avgMoment (hn : 2 ≤ n) (p : SurfacePrior n) (q : PoissonPrior n)
    {x : E n} (hx : x ∈ S n 1) :
    Integrable (fun z => poissonDensity n z * ker n (x-z)) (sigma n (1/2)) ∧
    (∫ z, poissonDensity n z * ker n (x-z) ∂sigma n (1/2)) = pot n (rhoD n) x := by
  letI : IsProbabilityMeasure (rhoD n) := ⟨rhoD_prob p⟩
  letI : IsFiniteMeasure (sigma n (1/2)) := prob_finite (sigma_prob p (by norm_num))
  have h := avgInt hn p (fun z => ker n (x-z)) (by
    intro z hz
    have ne : x-z ≠ 0 := sub_ne_zero.mpr (fun e => by
      have hh := mem_S.mp hx
      rw [e,mem_S.mp hz] at hh
      norm_num at hh)
    exact ((ker_contAt ne).comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt)
  have hd : ∀ᵐ y ∂rhoD n, y ∈ D n := rhoD_carried n
  constructor
  · simpa only [uncurry,integral_mul_const,poissonDensity] using h.integral_prod_right
  · simp only [poissonDensity,← integral_mul_const]
    rw [← integral_integral_swap h]
    exact integral_congr_ae (hd.mono fun y hy =>
      q.represent _ (by norm_num) y ((D_norm hn hy).trans_lt (by norm_num)) x
        (by rw [mem_S.mp hx]; norm_num))
end
end Baratchart
