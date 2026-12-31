import ErgodicLoss
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
def ProperV (V : Vec ι→ℝ) : Prop :=
  ContinuousOn V cone ∧ ∀ t : ℝ,∃ R : ℝ,∀ x,NN x→R≤‖x‖→t<V x
/-- Extended positive and negative logarithmic parts, including the source
convention log(0)=-infinity (Real.log 0 alone would not encode this). -/
def logPlus (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.log u)
def logMinus (u : ℝ) : ℝ≥0∞ := if u=0 then ⊤ else ENNReal.ofReal (-Real.log u)
def A2 (μ : Measure Ω) (A : Ω→Vec ι→Mat ι) : Prop :=
  ∃ (V : Vec ι→ℝ) (α β : Ω→ℝ), ProperV V ∧ Measurable α ∧ Measurable β ∧
    (∀ω,0≤α ω ∧ 0≤β ω) ∧
    (∀ω x,NN x→V (pop A ω x)≤α ω*V x+β ω) ∧
    (∫⁻ω,logPlus (α ω) ∂μ)<(∫⁻ω,logMinus (α ω) ∂μ) ∧
    (∫⁻ω,logPlus (β ω) ∂μ)<⊤
def A4Moment (A : Ω→Vec ι→Mat ι) (ω : Ω) : ℝ≥0∞ :=
  ⨆ x : {x : Vec ι // NN x ∧ ‖x‖≤1},logPlus
    (‖pop A ω x‖+‖fderivWithin ℝ (pop A ω) cone x‖+‖iteratedFDerivWithin ℝ 2 (pop A ω) cone x‖)
/-- Source A4, with derivatives within the closed orthant, and optional
extension away from it via standard Borel extension. -/
def A4 (μ : Measure Ω) (A : Ω→Vec ι→Mat ι) : Prop :=
  BorelMat A ∧ (∀ω,ContDiffOn ℝ 2 (pop A ω) (cone (ι:=ι))) ∧ (∫⁻ω,A4Moment A ω ∂μ)<⊤
def A6 (A : Ω→Vec ι→Mat ι) : Prop :=
  ∀ ω x,NN x→∀ i l,∃ d : ℝ,0≤d ∧
    HasDerivWithinAt (fun t=>pop A ω (Function.update x l t) i) d (Ici 0) (x l)
/-- Known prior: Benaïm–Schreiber 2009, Appendix B Proposition4 p30,
which proves pullback dissipativeness under A2. Its conclusion yields a
finite bound on all terms of each fixed deterministic pullback trajectory
(the finitely many initial terms can be included). This general result
does not assume γ or A3/A5, and is not the critical extinction theorem. -/
def Prop4Input (μ : Measure Ω) (T : Ω ≃ᵐ Ω) : Prop :=
  MeasurePreserving T μ μ→ErgodicOn μ T→
  ∀ A : Ω→Vec ι→Mat ι,(∀ω x,NN x→MNN (A ω x))→A2 μ A→
    ∀ x,NN x→∀ᵐ ω ∂μ,∃R:ℝ,∀n,‖pull T A x n ω‖≤R
theorem A4_basic (μ : Measure Ω) (A : Ω→Vec ι→Mat ι) (h : A4 μ A) :
    BorelMat A ∧ ∀ω,ContinuousOn (pop A ω) (cone (ι:=ι)) :=
  ⟨h.1,fun ω=>(h.2.1 ω).continuousOn⟩
end
end BS
