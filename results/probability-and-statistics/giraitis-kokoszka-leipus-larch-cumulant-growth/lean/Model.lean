import Growth
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace Larch
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology
abbrev Ω := ℤ→ℝ
/-- Standard normal measure, exactly its ordinary density. -/
def stdNormal : Measure ℝ :=
  volume.withDensity (fun x=>ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(x^2)/2)))
/-- The probability space is the actual space of two-sided Gaussian innovations.
Finite rectangle independence and marginal normality are explicit. -/
structure GaussianLaw (μ : Measure Ω) : Prop where
  probability : IsProbabilityMeasure μ
  marginal : ∀ t : ℤ, Measure.map (fun x : Ω=>x t) μ=stdNormal
  independent : ∀ (T : Finset ℤ) (A : ℤ→Set ℝ), (∀ t∈T,MeasurableSet (A t)) →
    μ {x | ∀ t∈T,x t∈A t}=∏ t∈T, μ {x | x t∈A t}
  fourth : ∀ t : ℤ, (∫ x : Ω,(x t)^4 ∂μ)=3

def GaussianProductExists : Prop := ∃ μ : Measure Ω, GaussianLaw μ

def center (μ : Measure Ω) (X : Ω→ℝ) (x : Ω) : ℝ := X x-∫ y,X y ∂μ
def Y (μ : Measure Ω) (R : ℤ→Ω→ℝ) (t : ℤ) : Ω→ℝ := center μ (fun x=>(R t x)^2)
def cov (μ : Measure Ω) (X Z : Ω→ℝ) : ℝ := ∫ x, center μ X x*center μ Z x ∂μ
/-- Actual fourth cumulant (equivalent to partition Möbius formula, for L^4 variables). -/
def cum4 (μ : Measure Ω) (X : Groups→Ω→ℝ) : ℝ :=
  (∫ x, ∏ g : Groups, center μ (X g) x ∂μ) -
    cov μ (X 0) (X 1)*cov μ (X 2) (X 3) -
    cov μ (X 0) (X 2)*cov μ (X 1) (X 3) -
    cov μ (X 0) (X 3)*cov μ (X 1) (X 2)

def randomPoly {I : Type} [Fintype I] (w : Groups→I→ℝ) (L : Groups→I→List ℤ)
    (g : Groups) (x : Ω) : ℝ := ∑ a : I,w g a*monomial x (L g a)
/-- Classical Leonov–Shiryaev formula specialized to independent standard Gaussians,
followed by finite polynomial multilinearity. Universal polynomial statement, no LARCH
coefficients, truncation or lower-bound conclusion. -/
def WickPolynomialLaw : Prop := ∀ μ : Measure Ω, GaussianLaw μ →
  ∀ (I : Type) [Fintype I] (w : Groups→I→ℝ) (L : Groups→I→List ℤ),
    cum4 μ (randomPoly w L)=diagramPolynomial w L

def convergesLp (μ : Measure Ω) (p : ℝ≥0∞) (X : ℕ→Ω→ℝ) (Z : Ω→ℝ) : Prop :=
  Tendsto (fun n=>eLpNorm (fun x=>X n x-Z x) p μ) atTop (𝓝 0)
/-- Generic L^4 continuity of the joint cumulant, a standard consequence of Hölder
and multilinearity, stated on actual functions and measure. -/
def CumulantContinuity : Prop :=
  ∀ μ : Measure Ω, IsProbabilityMeasure μ →
  ∀ (X : ℕ→Groups→Ω→ℝ) (Z : Groups→Ω→ℝ),
    (∀ n g,MemLp (X n g) 4 μ) → (∀ g,MemLp (Z g) 4 μ) →
    (∀ g,convergesLp μ 4 (fun n=>X n g) (Z g)) →
    Tendsto (fun n=>cum4 μ (X n)) atTop (𝓝 (cum4 μ Z))
/-- Generic square/product Hölder continuity. -/
def SquareContinuity : Prop :=
  ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    ∀ (X : ℕ→Ω→ℝ) (Z : Ω→ℝ),
      (∀ n,MemLp (X n) 8 μ)→MemLp Z 8 μ→convergesLp μ 8 X Z→
      (∀ n,MemLp (fun x=>(X n x)^2) 4 μ)∧MemLp (fun x=>(Z x)^2) 4 μ∧
      convergesLp μ 4 (fun n x=>(X n x)^2) (fun x=>(Z x)^2)
/-- The standard L^p upgrade from L^2 convergence and uniform L^10 boundedness
(Fatou and interpolation or uniform integrability). Generic, not model-specific. -/
def LpUpgrade : Prop :=
  ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    ∀ (X : ℕ→Ω→ℝ) (Z : Ω→ℝ),
      (∀ n,MemLp (X n) 10 μ) → MemLp Z 2 μ →
      (∃ B : ℝ≥0∞, B<⊤ ∧ ∀ n,eLpNorm (X n) 10 μ≤B) →
      convergesLp μ 2 X Z →
      MemLp Z 8 μ ∧ (∀ n,MemLp (X n) 8 μ) ∧ convergesLp μ 8 X Z

/-- All sample laws of the sequence are preserved by integer shifts. -/
def stationary (μ : Measure Ω) (R : ℤ→Ω→ℝ) : Prop :=
  ∀ h : ℤ,Measure.map (fun x : Ω=>fun t=>R (t+h) x) μ =
    Measure.map (fun x : Ω=>fun t=>R t x) μ
def past (t : ℤ) (x : Ω) : {s : ℤ // s<t}→ℝ := fun s=>x s.1
def pastMeasurable (μ : Measure Ω) (t : ℤ) (S : Ω→ℝ) : Prop :=
  ∃ g : ({s : ℤ // s<t}→ℝ)→ℝ, Measurable g ∧ ∀ᵐ x ∂μ,S x=g (past t x)
def lagPartial (b : ℕ→ℝ) (R : ℤ→Ω→ℝ) (t : ℤ) (N : ℕ) (x : Ω) : ℝ :=
  ∑ j∈Finset.range N,b j*R (t-(j:ℤ)-1) x
/-- Exact LARCH recurrence with past-measurable sigma and L²-convergent lag sum.
Also includes genuine stationarity and the Volterra L²-limit, not an array model. -/
structure LarchModel (μ : Measure Ω) (b : ℕ→ℝ) (R σ : ℤ→Ω→ℝ) : Prop where
  measurableR : ∀ t,Measurable (R t)
  measurableSigma : ∀ t,Measurable (σ t)
  returnLp2 : ∀ t,MemLp (R t) 2 μ
  sigmaLp2 : ∀ t,MemLp (σ t) 2 μ
  causal : ∀ t,pastMeasurable μ t (σ t)
  causalReturn : ∀ t,pastMeasurable μ (t+1) (R t)
  stationaryR : stationary μ R
  product : ∀ t,∀ᵐ x ∂μ,R t x=x t*σ t x
  lagSeries : ∀ t,convergesLp μ 2 (lagPartial b R t) (fun x=>σ t x-1)
  expansionL2 : ∀ t,convergesLp μ 2 (fun n=>returnTrunc b n t) (R t)

/-- GRS 2000 Theorem 2.1 / equation (2.1), at intercept 1. Only the prior existence
and orthogonal Volterra expansion and recurrence; no cumulant statement. -/
def GRSExistence : Prop := ∀ μ : Measure Ω, GaussianLaw μ → ∀ b : ℕ→ℝ,
  Summable (fun j=>b j^2) → (∑' j,b j^2)<1→
  ∃ R σ : ℤ→Ω→ℝ,LarchModel μ b R σ

def CovAsymptotic (μ : Measure Ω) (R : ℤ→Ω→ℝ) (d : ℝ) : Prop :=
  ∃ C : ℝ,0<C∧Tendsto (fun k : ℕ=>cov μ (Y μ R 0) (Y μ R (k:ℤ))/(C*(k:ℝ)^(2*d-1))) atTop (𝓝 1)

/-- The interpolated partial-sum paths live in the actual continuous-map space on [0,1]. -/
abbrev U := Set.Icc (0:ℝ) 1
abbrev CPath := ContinuousMap U ℝ
local instance : MeasurableSpace CPath := borel CPath
def ramp (N j : ℕ) : CPath where
  toFun u := min 1 (max 0 ((N:ℝ)*(u:ℝ)-(j:ℝ)))
  continuous_toFun := continuous_const.min (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))
def interpolationPath (μ : Measure Ω) (R : ℤ→Ω→ℝ) (d : ℝ) (N : ℕ) (x : Ω) : CPath :=
  ((N:ℝ)^(-(1/2+d))) • ∑ j∈Finset.range N,(Y μ R ((j:ℤ)+1) x) • ramp N j
def fbmCov (d a : ℝ) (u v : U) : ℝ :=
  a^2*((u:ℝ)^(1+2*d)+(v:ℝ)^(1+2*d)-|(u:ℝ)-(v:ℝ)|^(1+2*d))/2
/-- Characteristic functions of all finite-dimensional marginals of the centered,
scaled fractional Brownian motion of Hurst exponent 1/2+d. -/
def FBMLaw (ν : Measure CPath) (d a : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ (m : ℕ) (t : Fin m→U) (z : Fin m→ℝ),
    (∫ p : CPath,Real.cos (∑ i,z i*p (t i)) ∂ν) =
      Real.exp (-(∑ i : Fin m,∑ j : Fin m,z i*z j*fbmCov d a (t i) (t j))/2) ∧
    (∫ p : CPath,Real.sin (∑ i,z i*p (t i)) ∂ν)=0

/-- Weak convergence against bounded continuous tests in the uniform continuous-path
space, plus negligible maximum jump of the actual step partial-sum path. Together
these give the D[0,1] functional limit with the same continuous limit. -/
def FunctionalLimit (μ : Measure Ω) (R : ℤ→Ω→ℝ) (d : ℝ) : Prop :=
  (∃ ν : Measure CPath, ∃ a : ℝ,0<a ∧ FBMLaw ν d a ∧
    ∀ f : CPath→ℝ,Continuous f→(∃ B : ℝ,∀ p,|f p|≤B)→
      Tendsto (fun N : ℕ=>∫ x,f (interpolationPath μ R d N x) ∂μ) atTop (𝓝 (∫ p,f p ∂ν))) ∧
  ∀ η : ℝ,0<η→
    Tendsto (fun N : ℕ=> μ {x | ∃ j∈Finset.range N,
      η < (N:ℝ)^(-(1/2+d))*|Y μ R ((j:ℤ)+1) x|}) atTop (𝓝 0)

/-- GKLT 2000 Theorems 2.2–2.3, actual sufficient Gaussian smallness threshold,
written with the known continuous-limit interpolation corollary. -/
def GKLTLimit : Prop := ∀ μ : Measure Ω,GaussianLaw μ→
  ∀ d c : ℝ, 0<d→d<1/2→0<c→
  7*Real.sqrt 3*(∑' j,powerWeights d c j^2)<1→
  ∀ R σ : ℤ→Ω→ℝ,LarchModel μ (powerWeights d c) R σ→
  CovAsymptotic μ R d∧FunctionalLimit μ R d

end
end Larch
