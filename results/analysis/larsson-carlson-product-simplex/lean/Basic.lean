import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section

/-- Reciprocal exponents: d=0 means p=∞, and d>0 means p=1/d. -/
def exponent (d:ℝ) : ℝ≥0∞ := if d=0 then ∞ else ENNReal.ofReal (1/d)
def L {α:Type*} [MeasurableSpace α] (d:ℝ) (μ:Measure α) (f:α→ℝ≥0) : ℝ≥0∞ := eLpNorm f (exponent d) μ

def mulF {α:Type*} (f g:α→ℝ≥0) : α→ℝ≥0 := fun x=>f x*g x
def powF {α:Type*} (f:α→ℝ≥0) (a:ℝ) : α→ℝ≥0 := fun x=>f x^a

def indic {α:Type*} (E:Set α) (c:ℝ≥0) : α→ℝ≥0 := E.indicator (fun _=>c)

structure Params where
  θ : ℝ
  d : ℝ
  d0 : ℝ
  d1 : ℝ
  θ_pos : 0<θ
  θ_lt : θ<1
  d0_nonneg : 0≤d0
  d1_nonneg : 0≤d1
  q_nonneg : θ*d0+(1-θ)*d1≤d

def Params.dq (p:Params) : ℝ := p.d-(p.θ*p.d0+(1-p.θ)*p.d1)
lemma Params.dq_nonneg (p:Params) : 0≤p.dq := sub_nonneg.mpr p.q_nonneg
lemma Params.d_nonneg (p:Params) : 0≤p.d := by
  have h0 := mul_nonneg p.θ_pos.le p.d0_nonneg
  have h1 := mul_nonneg (sub_nonneg.mpr p.θ_lt.le) p.d1_nonneg
  linarith [p.q_nonneg]
lemma Params.d_pos_of_dq (p:Params) (hq:0<p.dq) : 0<p.d := by
  unfold Params.dq at hq
  have h0:=mul_nonneg p.θ_pos.le p.d0_nonneg
  have h1:=mul_nonneg (sub_nonneg.mpr p.θ_lt.le) p.d1_nonneg
  linarith

structure Weights (α:Type*) [MeasurableSpace α] where
  w : α→ℝ≥0
  w0 : α→ℝ≥0
  w1 : α→ℝ≥0
  mw : Measurable w
  mw0 : Measurable w0
  mw1 : Measurable w1
  pos0 : ∀ x, 0<w0 x
  pos1 : ∀ x, 0<w1 x

def B {α:Type*} [MeasurableSpace α] (p:Params) (w:Weights α) (x:α) : ℝ≥0 :=
  w.w x/(w.w0 x ^ p.θ*w.w1 x ^ (1-p.θ))
def ratio {α:Type*} [MeasurableSpace α] (w:Weights α) (x:α) : ℝ≥0 := w.w0 x/w.w1 x

def shell {α:Type*} [MeasurableSpace α] (w:Weights α) (m:ℤ) : Set α :=
  {x | (2:ℝ≥0)^m ≤ ratio w x ∧ ratio w x < (2:ℝ≥0)^(m+1)}

def Bound {α:Type*} [MeasurableSpace α] (d:ℝ) (μ:Measure α) (f:α→ℝ≥0) (H:ℝ≥0) : Prop := L d μ f≤(H:ℝ≥0∞)

/-- Use all positive finite upper bounds for the endpoint norms. This is equivalent
 to the usual inequality on the common finite-norm domain; zero norms are recovered by a limit. -/
def TestBound {α:Type*} [MeasurableSpace α] (p:Params) (μ:Measure α)
    (w:Weights α) (A:ℝ≥0) : Prop :=
  ∀ f:α→ℝ≥0, Measurable f → ∀ H0 H1:ℝ≥0, 0<H0 → 0<H1 →
    Bound p.d0 μ (mulF w.w0 f) H0 → Bound p.d1 μ (mulF w.w1 f) H1 →
    Bound p.d μ (mulF w.w f) (A*H0^p.θ*H1^(1-p.θ))
def Holds {α:Type*} [MeasurableSpace α] (p:Params) (μ:Measure α) (w:Weights α) : Prop :=
  ∃ A:ℝ≥0, TestBound p μ w A

def Literal {α:Type*} [MeasurableSpace α] (p:Params) (μ:Measure α) (w:Weights α) (A:ℝ≥0) : Prop :=
  ∀ f:α→ℝ≥0, Measurable f → L p.d0 μ (mulF w.w0 f)<∞ → L p.d1 μ (mulF w.w1 f)<∞ →
    L p.d μ (mulF w.w f)≤(A:ℝ≥0∞)*(L p.d0 μ (mulF w.w0 f))^p.θ*(L p.d1 μ (mulF w.w1 f))^(1-p.θ)

lemma literal_to_test {α:Type*} [MeasurableSpace α] {p:Params} {μ:Measure α} {w:Weights α} {A:ℝ≥0}
    (h:Literal p μ w A) : TestBound p μ w A := by
  intro f hf H0 H1 h0 h1 b0 b1
  unfold Bound at *
  refine (h f hf (b0.trans_lt ENNReal.coe_lt_top) (b1.trans_lt ENNReal.coe_lt_top)).trans ?_
  simp only [ENNReal.coe_mul,ENNReal.coe_rpow_of_nonneg _ p.θ_pos.le, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr p.θ_lt.le)]
  gcongr <;> linarith [p.θ_pos,p.θ_lt]

lemma test_to_literal {α:Type*} [MeasurableSpace α] {p:Params} {μ:Measure α} {w:Weights α} {A:ℝ≥0}
    (h:TestBound p μ w A) : Literal p μ w A := by
  intro f hf h0 h1
  let a := (L p.d0 μ (mulF w.w0 f)).toNNReal
  let b := (L p.d1 μ (mulF w.w1 f)).toNNReal
  have ha : (a:ℝ≥0∞)=L p.d0 μ (mulF w.w0 f) := ENNReal.coe_toNNReal h0.ne
  have hb : (b:ℝ≥0∞)=L p.d1 μ (mulF w.w1 f) := ENNReal.coe_toNNReal h1.ne
  have c0 : Continuous (fun t:ℝ≥0 => (a+t)^p.θ) :=
    (NNReal.continuous_rpow_const p.θ_pos.le).comp (continuous_const.add continuous_id)
  have c1 : Continuous (fun t:ℝ≥0 => (b+t)^(1-p.θ)) :=
    (NNReal.continuous_rpow_const (sub_nonneg.mpr p.θ_lt.le)).comp (continuous_const.add continuous_id)
  have hc : Continuous (fun t:ℝ≥0 => (↑(A*(a+t)^p.θ*(b+t)^(1-p.θ)):ℝ≥0∞)) :=
    ENNReal.continuous_coe.comp ((continuous_const.mul c0).mul c1)
  have hlim := hc.continuousWithinAt (s:=Ioi (0:ℝ≥0)) (x:=0)
  have he : ∀ᶠ t:ℝ≥0 in 𝓝[>] 0, L p.d μ (mulF w.w f)≤(↑(A*(a+t)^p.θ*(b+t)^(1-p.θ)):ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    exact h f hf (a+t) (b+t) (by positivity) (by positivity)
      (by unfold Bound; rw [←ha]; exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right t.2))
      (by unfold Bound; rw [←hb]; exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right t.2))
  have hle := ge_of_tendsto hlim he
  simpa only [add_zero,ENNReal.coe_mul,ENNReal.coe_rpow_of_nonneg _ p.θ_pos.le,
    ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr p.θ_lt.le),ha,hb] using hle

theorem test_iff_literal {α:Type*} [MeasurableSpace α] (p:Params) (μ:Measure α) (w:Weights α) (A:ℝ≥0) :
  TestBound p μ w A ↔ Literal p μ w A := ⟨test_to_literal,literal_to_test⟩

end
end Carlson
