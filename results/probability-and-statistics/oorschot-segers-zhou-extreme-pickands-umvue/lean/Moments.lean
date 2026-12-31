import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology BigOperators ENNReal
namespace Pickands

variable {Ω Ξ:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Ordinary finite second moment, retaining first-moment integrability
explicitly. This is equivalent to L² for probability measures. -/
def L2 (μ:Measure Ω) (f:Ω→ℝ):Prop :=
  Integrable f μ ∧ Integrable (fun x=>f x^2) μ

def mean (μ:Measure Ω) (f:Ω→ℝ):ℝ := ∫ x,f x ∂μ
def variance (μ:Measure Ω) (f:Ω→ℝ):ℝ := mean μ (fun x=>f x^2)-(mean μ f)^2

lemma L2.congr {μ:Measure Ω} {f g:Ω→ℝ} (hf:L2 μ f) (he:f=ᵐ[μ] g):L2 μ g :=
  ⟨hf.1.congr he,hf.2.congr (he.fun_comp (fun x:ℝ=>x^2))⟩

lemma L2.bound {μ:Measure Ω} {f B:Ω→ℝ} (hf:AEStronglyMeasurable f μ)
    (hB:L2 μ B) (hb:∀ᵐ x ∂μ, |f x|≤B x):L2 μ f := by
  constructor
  · apply Integrable.mono' hB.1 hf
    filter_upwards [hb] with x hx
    simpa [Real.norm_eq_abs] using hx
  · apply Integrable.mono' hB.2 (hf.pow 2)
    filter_upwards [hb] with x hx
    change ‖(f x)^2‖ ≤ (B x)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2

lemma L2.zero (μ:Measure Ω):L2 μ (fun _=>0):=by
  unfold L2; simp

lemma L2.const (μ:Measure Ω) [IsFiniteMeasure μ] (c:ℝ):L2 μ (fun _=>c):=
  ⟨integrable_const _,integrable_const _⟩

lemma L2.abs {μ:Measure Ω} {f:Ω→ℝ} (hf:L2 μ f):L2 μ (fun x=>|f x|):=by
  refine ⟨by simpa [Real.norm_eq_abs] using hf.1.norm,?_⟩
  simpa [sq_abs] using hf.2

lemma L2.add {μ:Measure Ω} {f g:Ω→ℝ} (hf:L2 μ f) (hg:L2 μ g):L2 μ (fun x=>f x+g x):=by
  refine ⟨hf.1.add hg.1,?_⟩
  apply Integrable.mono' ((hf.2.const_mul (2:ℝ)).add (hg.2.const_mul (2:ℝ)))
    ((hf.1.add hg.1).aestronglyMeasurable.pow 2)
  filter_upwards with x
  change ‖(f x+g x)^2‖≤2*f x^2+2*g x^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f x-g x)]

lemma L2.smul {μ:Measure Ω} {f:Ω→ℝ} (hf:L2 μ f) (a:ℝ):L2 μ (fun x=>a*f x):=by
  refine ⟨hf.1.const_mul a,?_⟩
  simpa [mul_pow] using hf.2.const_mul (a^2)

lemma L2.neg {μ:Measure Ω} {f:Ω→ℝ} (hf:L2 μ f):L2 μ (fun x=>-f x):=by
  simpa only [neg_one_mul] using hf.smul (-1)

lemma L2.sub {μ:Measure Ω} {f g:Ω→ℝ} (hf:L2 μ f) (hg:L2 μ g):L2 μ (fun x=>f x-g x):=by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma L2.finset_sum {ι:Type*} {μ:Measure Ω} (S:Finset ι) (f:ι→Ω→ℝ)
    (hf:∀ i∈S,L2 μ (f i)):L2 μ (fun x=>∑ i∈S,f i x):=by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using L2.zero μ
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi)))

lemma L2.mul_integrable {μ:Measure Ω} {f g:Ω→ℝ} (hf:L2 μ f) (hg:L2 μ g):
    Integrable (fun x=>f x*g x) μ:=by
  apply Integrable.mono' (hf.2.add hg.2)
    (hf.1.aestronglyMeasurable.mul hg.1.aestronglyMeasurable)
  filter_upwards with x
  change ‖f x*g x‖≤f x^2+g x^2
  rw [Real.norm_eq_abs,abs_mul,←sq_abs (f x),←sq_abs (g x)]
  nlinarith [sq_nonneg (|f x|-|g x|),mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]

lemma L2.map_iff {μ:Measure Ω} {ν:Measure Ξ} {φ:Ω→Ξ} {f:Ξ→ℝ}
    (hφ:Measurable φ) (hf:Measurable f) (he:Measure.map φ μ=ν):
    L2 μ (f∘φ) ↔ L2 ν f:=by
  rw [←he]
  unfold L2
  have h1:=integrable_map_measure (μ:=μ) (g:=f) hf.aestronglyMeasurable hφ.aemeasurable
  have h2:=integrable_map_measure (μ:=μ) (g:=fun y=>f y^2) (hf.pow_const 2).aestronglyMeasurable hφ.aemeasurable
  exact and_congr h1.symm h2.symm

lemma mean_map {μ:Measure Ω} {ν:Measure Ξ} {φ:Ω→Ξ} {f:Ξ→ℝ}
    (hφ:Measurable φ) (hf:Measurable f) (he:Measure.map φ μ=ν):
    mean μ (f∘φ)=mean ν f:=by
  unfold mean
  rw [←he,integral_map hφ.aemeasurable hf.aestronglyMeasurable]
  rfl

lemma mean_add {μ:Measure Ω} {f g:Ω→ℝ} (hf:Integrable f μ) (hg:Integrable g μ):
    mean μ (fun x=>f x+g x)=mean μ f+mean μ g:=integral_add hf hg
lemma mean_sub {μ:Measure Ω} {f g:Ω→ℝ} (hf:Integrable f μ) (hg:Integrable g μ):
    mean μ (fun x=>f x-g x)=mean μ f-mean μ g:=integral_sub hf hg
lemma mean_smul (μ:Measure Ω) (a:ℝ) (f:Ω→ℝ):
    mean μ (fun x=>a*f x)=a*mean μ f:=integral_const_mul a f
lemma mean_const (μ:Measure Ω) [IsProbabilityMeasure μ] (a:ℝ):mean μ (fun _=>a)=a:=by simp [mean]
lemma mean_congr {μ:Measure Ω} {f g:Ω→ℝ} (h:f=ᵐ[μ] g):mean μ f=mean μ g:=integral_congr_ae h

lemma mean_finset_sum {ι:Type*} {μ:Measure Ω} (S:Finset ι) (f:ι→Ω→ℝ)
    (hf:∀ i∈S,Integrable (f i) μ):
    mean μ (fun x=>∑ i∈S,f i x)=∑ i∈S,mean μ (f i):=integral_finsetSum S hf

lemma variance_smul (μ:Measure Ω) (a:ℝ) (f:Ω→ℝ):
    variance μ (fun x=>a*f x)=a^2*variance μ f:=by
  unfold variance
  rw [show (fun x:Ω=>(a*f x)^2)=(fun x=>a^2*f x^2) by funext x; ring,
    mean_smul,mean_smul]
  ring

lemma variance_map {μ:Measure Ω} {ν:Measure Ξ} {φ:Ω→Ξ} {f:Ξ→ℝ}
    (hφ:Measurable φ) (hf:Measurable f) (he:Measure.map φ μ=ν):
    variance μ (f∘φ)=variance ν f:=by
  unfold variance
  rw [mean_map hφ hf he,show (fun x:Ω=>(f∘φ) x^2)=(fun y:Ξ=>f y^2)∘φ by rfl,
    mean_map hφ (hf.pow_const 2) he]

/-- Generic elementary L² fact: convergence of mean squared error to zero
implies convergence of variances. It is exposed as a typed classical
premise only, independent of distributions, estimators and sample sizes.
This is the standard Hilbert-space continuity of mean and second moment
(Cauchy–Schwarz on a probability space). -/
def KnownVarianceContinuity : Prop :=
  ∀ {Y:Type} [MeasurableSpace Y] (μ:Measure Y) [IsProbabilityMeasure μ]
    (f:ℝ→Y→ℝ) (g:Y→ℝ), L2 μ g→
    (∀ᶠ a:ℝ in atTop,L2 μ (f a))→
    Tendsto (fun a:ℝ=>mean μ (fun x=>(f a x-g x)^2)) atTop (𝓝 0)→
    Tendsto (fun a:ℝ=>variance μ (f a)) atTop (𝓝 (variance μ g))

/-- A fixed square-integrable dominating error yields an actual
mean-square convergence statement, with the exact inverse-parameter
bound proved, not assumed as part of the continuity theorem. -/
theorem mse_of_uniform_bound {μ:Measure Ω} (f:ℝ→Ω→ℝ) (g B:Ω→ℝ)
    (hB:L2 μ B) (hg:L2 μ g)
    (hf:∀ a:ℝ,1≤a→L2 μ (f a))
    (he:∀ a:ℝ,1≤a→∀ᵐ x ∂μ,|f a x-g x|≤B x/a):
    Tendsto (fun a:ℝ=>mean μ (fun x=>(f a x-g x)^2)) atTop (𝓝 0):=by
  have hupper:∀ᶠ a:ℝ in atTop,
      0≤mean μ (fun x=>(f a x-g x)^2) ∧
      mean μ (fun x=>(f a x-g x)^2)≤mean μ (fun x=>B x^2)*a⁻¹^2:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
    have ha0:0<a:=by linarith
    have hL:= (hf a ha).sub hg
    constructor
    · exact integral_nonneg (fun _=>sq_nonneg _)
    · rw [mul_comm,←mean_smul]
      apply integral_mono_ae hL.2 (hB.2.const_mul (a⁻¹^2))
      filter_upwards [he a ha] with x hx
      change (f a x-g x)^2≤a⁻¹^2*B x^2
      have hB0:0≤B x/a:=(abs_nonneg _).trans hx
      have hh:=pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs,div_eq_mul_inv,mul_pow,mul_comm] at hh
      exact hh
  have hi:Tendsto (fun a:ℝ=>a⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have hc:Tendsto (fun _:ℝ=>mean μ (fun x=>B x^2)) atTop (𝓝 (mean μ (fun x=>B x^2))):=tendsto_const_nhds
  have hh:=hc.mul (hi.pow 2)
  have hT:Tendsto (fun a:ℝ=>mean μ (fun x=>B x^2)*a⁻¹^2) atTop (𝓝 0):=by simpa using hh
  exact squeeze_zero' (hupper.mono (fun _ h=>h.1)) (hupper.mono (fun _ h=>h.2)) hT

#print axioms L2.bound
#print axioms L2.add
#print axioms L2.map_iff
#print axioms mse_of_uniform_bound
end Pickands
