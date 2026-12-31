import MomentRates
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators
namespace StrausWilf

/-- Actual Gaussian probability and ordinary moments, using the
normalized standard Gaussian density on the real line. -/
def normalDensity (x:ℝ):ℝ := Real.exp (-(x^2)/2)/Real.sqrt (2*Real.pi)
def normalCDF (t:ℝ):ℝ := ∫ x in Set.Iic t,normalDensity x
def actualGaussianMoment (r:ℕ):ℝ := ∫ x:ℝ,x^r*normalDensity x

/-- Prior classical Isserlis (1918) moment/pairing identity for standard
normal, and Fréchet–Shohat moment-convergence theorem, specialized only
to the known moment-determinate standard normal. All finite spaces and
finite uniform probabilities are arbitrary, not this table model. -/
structure GaussianLimitLaws : Prop where
  pairing : ∀ r:ℕ,gaussianMoment r=actualGaussianMoment r
  frechetShohat :
    ∀ (Ω:ℕ→Type) [∀ n,Fintype (Ω n)] [∀ n,Nonempty (Ω n)]
      (Y:∀ n,Ω n→ℝ),
      (∀ r:ℕ,Tendsto (fun n=>moment (Y n) r) atTop (𝓝 (actualGaussianMoment r))) →
      ∀ t:ℝ,Tendsto (fun n=>cdf (Y n) t) atTop (𝓝 (normalCDF t))

lemma table_nonempty (n:ℕ):Nonempty (Table n) := by
  by_cases hn:0<n
  · exact ⟨fun _=>⟨0,hn⟩⟩
  · have he:n=0:=by omega
    subst n
    exact ⟨fun c=>Fin.elim0 c.1⟩

theorem fixed_moment_convergence (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (r:ℕ):
    Tendsto (fun n=>moment (Z n) r) atTop (𝓝 (gaussianMoment r)) := by
  classical
  obtain ⟨C,hC,h⟩:=standardized_moment_rates law cl br r
  let q:ℕ:=if Odd r then 1 else 2
  have hq:q≠0:=by unfold q; split <;> decide
  have hi : Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0) := by
    simpa [one_div,Function.comp_def] using ((tendsto_inv_atTop_zero : Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop)
  have hsmall : Tendsto (fun n:ℕ=>C*(1/(n:ℝ))^q) atTop (𝓝 0) := by
    have H:=(hi.pow q).const_mul C
    simpa [zero_pow hq] using H
  apply Metric.tendsto_atTop.mpr
  intro d hd
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hsmall.eventually (Iio_mem_nhds hd))
  refine ⟨max N 100,?_⟩
  intro n hn
  rw [Real.dist_eq]
  exact (h n ((le_max_right _ _).trans hn)).trans_lt (hN n ((le_max_left _ _).trans hn))

theorem straus_wilf_CLT (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (gl:GaussianLimitLaws) :
    ∀ t:ℝ,Tendsto (fun n:ℕ=>cdf (Z n) t) atTop (𝓝 (normalCDF t)) := by
  letI : ∀ n,Fintype (Table n):=fun _=>inferInstance
  letI : ∀ n,Nonempty (Table n):=table_nonempty
  apply gl.frechetShohat Table Z
  intro r
  rw [←gl.pairing]
  exact fixed_moment_convergence law cl br r

theorem actual_moment_convergence (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (gl:GaussianLimitLaws)(r:ℕ):
    Tendsto (fun n=>moment (Z n) r) atTop (𝓝 (actualGaussianMoment r)) := by
  rw [←gl.pairing]
  exact fixed_moment_convergence law cl br r

theorem actual_even_rate (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (gl:GaussianLimitLaws)(r:ℕ)(hr:Even r) :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,100≤n→
    |moment (Z n) r-actualGaussianMoment r|≤C/(n:ℝ)^2 := by
  rw [←gl.pairing]
  exact even_moment_rate law cl br r hr

#print axioms straus_wilf_CLT
#print axioms actual_moment_convergence
#print axioms actual_even_rate
end StrausWilf
