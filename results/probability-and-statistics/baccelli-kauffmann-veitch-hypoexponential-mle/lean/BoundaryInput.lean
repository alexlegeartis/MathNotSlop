import Information
import Consistency
import Projection
import Curvature
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal
namespace BKV
noncomputable section
/-- Actual independence of the observations, specified on finite Borel rectangles. -/
def IndependentSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ)
    (d : Ω→ℕ→ℝ) : Prop :=
  ∀ n : ℕ, ∀ U : ℕ→Set ℝ, (∀ i, MeasurableSet (U i)) →
    P {ω | ∀ i<n, d ω i∈U i} = ∏ i∈Finset.range n, ν (U i)
def av {Ω : Type*} (d : Ω→ℕ→ℝ) (f : ℝ→ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i∈Finset.range n,f (d ω i))/Real.sqrt n
def smallError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (e : ℕ→Ω→ℝ) : Prop :=
  ∀ ε>0, Tendsto (fun n=>P {ω | ε≤|e n ω|}) atTop (𝓝 0)
def weakCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ→Ω→ℝ) (ν : Measure ℝ) : Prop :=
  ∀ t : ℝ, ν {t}=0 → Tendsto (fun n=>P {ω | X n ω≤t}) atTop (𝓝 (ν (Iic t)))
def stdNormal : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal
  (Real.exp (-(x^2/2))/Real.sqrt (2*Real.pi)))
def halfPlane : Set (ℝ×ℝ) := {q | 0≤q.2}
def qObj (A B C X Y v w : ℝ) : ℝ := v*X+w*Y-(A*v^2+2*B*v*w+C*w^2)/2
/-- Generic one-boundary likelihood projection theorem of Self–Liang (1987),
    Theorem 1 and its quadratic-approximation proof on pp. 605–606. The typed
    form below uses an unscaled score and compares the second coordinates of the
    two scaled maximizers. It is an input about arbitrary smooth local criteria,
    not an assumption about the BKV likelihood or its projected optimizer. -/
def BoundaryProjectionInput : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) (d : Ω→ℕ→ℝ) (θ : ℝ)
    (ell : ℝ×ℝ→ℝ→ℝ) (D1 D2 D3 : ℝ×ℝ→ℝ→ℝ→ℝ→ℝ)
    (S T : ℝ→ℝ) (A B C : ℝ) (est : ℕ→Ω→ℝ×ℝ)
    (proj : ℝ→ℝ→ℝ×ℝ) (ε K : ℝ),
    IndependentSample P ν d → (∀ i, Measurable (fun ω=>d ω i)) →
    (∀ n, Measurable (est n)) →
    0<ε → 0<K → (∀ q∈Metric.ball (θ,0) ε ∩ halfPlane, Measurable (ell q)) →
    (∀ q∈Metric.ball (θ,0) ε ∩ halfPlane, ∀ x v w,
      HasDerivAt (fun t:ℝ=>ell (q.1+t*v,q.2+t*w) x) (D1 q x v w) 0 ∧
      HasDerivAt (fun t:ℝ=>D1 (q.1+t*v,q.2+t*w) x v w) (D2 q x v w) 0 ∧
      HasDerivAt (fun t:ℝ=>D2 (q.1+t*v,q.2+t*w) x v w) (D3 q x v w) 0) →
    (∀ q∈Metric.ball (θ,0) ε ∩ halfPlane, ∀ x v w, |v|≤1 → |w|≤1 →
      |D1 q x v w|≤K*(1+x^6) ∧ |D2 q x v w|≤K*(1+x^6) ∧ |D3 q x v w|≤K*(1+x^6)) →
    Integrable (fun x : ℝ=>1+x^6) ν →
    (∀ x v w, D1 (θ,0) x v w=v*S x+w*T x) →
    (∀ v w, Integrable (fun x=>v*S x+w*T x) ν ∧
      (∫ x,v*S x+w*T x ∂ν)=0 ∧ Integrable (fun x=>(v*S x+w*T x)^2) ν ∧
      (∫ x,(v*S x+w*T x)^2 ∂ν)=A*v^2+2*B*v*w+C*w^2) →
    (∀ v w, Integrable (fun x=>D2 (θ,0) x v w) ν ∧
      (∫ x,D2 (θ,0) x v w ∂ν)= -(A*v^2+2*B*v*w+C*w^2)) →
    (∀ v w, v^2+w^2>0 → 0<A*v^2+2*B*v*w+C*w^2) →
    (∀ᵐ ω ∂P, Tendsto (fun n=>est n ω) atTop (𝓝 (θ,0)) ∧
      ∀ᶠ n in atTop, est n ω∈halfPlane ∧
        ∀ q∈Metric.ball (θ,0) ε ∩ halfPlane,
          ∑ i∈Finset.range n,ell q (d ω i) ≤ ∑ i∈Finset.range n,ell (est n ω) (d ω i)) →
    (∀ X Y, proj X Y∈halfPlane ∧
      ∀ q∈halfPlane, qObj A B C X Y q.1 q.2≤qObj A B C X Y (proj X Y).1 (proj X Y).2) →
    smallError P (fun n ω => Real.sqrt n*(est n ω).2-(proj (av d S n ω) (av d T n ω)).2)
/-- Scalar iid CLT and the standard continuous mapping / Slutsky rules for
    convergence in distribution; stated for arbitrary laws and functions. -/
structure LimitRules : Prop where
  normal : IsProbabilityMeasure stdNormal
  noatom : stdNormal {0}=0
  half : stdNormal (Iic 0)=ENNReal.ofReal (1/2)
  clt : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) (d : Ω→ℕ→ℝ) (f : ℝ→ℝ) (σ : ℝ),
    IndependentSample P ν d → (∀ i, Measurable (fun ω=>d ω i)) →
    Measurable f → Integrable f ν → Integrable (fun x=>(f x)^2) ν →
    (∫ x,f x ∂ν)=0 → (∫ x,(f x)^2 ∂ν)=σ^2 → 0<σ →
    weakCDF P (fun n ω=>av d f n ω/σ) stdNormal
  transfer : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℕ→Ω→ℝ) (ν : Measure ℝ) (f : ℝ→ℝ),
    IsProbabilityMeasure ν → (∀ n, Measurable (X n)) → (∀ n, Measurable (Y n)) →
    weakCDF P X ν → Continuous f → smallError P (fun n ω=>Y n ω-X n ω) →
    weakCDF P (fun n ω=>f (Y n ω)) (Measure.map f ν)
  tightSquare : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) (d : Ω→ℕ→ℝ) (f : ℝ→ℝ),
    IndependentSample P ν d → (∀ i, Measurable (fun ω=>d ω i)) →
    Measurable f → Integrable f ν → Integrable (fun x=>(f x)^2) ν →
    (∫ x,f x ∂ν)=0 → smallError P (fun n ω=>(av d f n ω)^2/(4*Real.sqrt n))
  aeEvent : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E F : ℕ→Set Ω), (∀ n, MeasurableSet (E n)) → (∀ n, MeasurableSet (F n)) →
    (∀ᵐ ω ∂P,∀ᶠ n in atTop, (ω∈E n ↔ ω∈F n)) →
    ∀ z, Tendsto (fun n=>P (F n)) atTop (𝓝 z) → Tendsto (fun n=>P (E n)) atTop (𝓝 z)
end
end BKV
