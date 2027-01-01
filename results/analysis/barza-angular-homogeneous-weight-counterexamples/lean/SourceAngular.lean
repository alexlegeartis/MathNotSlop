import Scope
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

/-- The literal printed angular expression of Theorem 3, for general degrees.
The counterexamples specialize β=0 and α=2(q/p−1). -/
def sourceTailMass (v:Point→ℝ) (β t:ℝ) : ℝ≥0∞ :=
  lineMass (fun s=>slicePrimitive v s*s^(-β-3)) (Ioi t)
def sourceA (u v:Point→ℝ) (α β p q:ℝ) : ℝ≥0∞ :=
  ⨆ t:Positive, ENNReal.ofReal ((t.val^(β-α)*slicePrimitive u t.val/slicePrimitive v t.val)^(1/q)*
    ((sourceTailMass v β t.val).toReal)^(1/q-1/p))

lemma sourceTail_zero (v:Point→ℝ) (t:ℝ) : sourceTailMass v 0 t=tailMass (slicePrimitive v) t := by
  unfold sourceTailMass tailMass
  norm_num
lemma sourceA_specialize (u v:Point→ℝ) (p q:ℝ) : sourceA u v (2*(q/p-1)) 0 p q=angularCriterion u v p q := by
  simp [sourceA,angularCriterion,angular,angularTerm,tail,sourceTail_zero]
lemma sourceA_one (u v:Point→ℝ) : sourceA u v 0 0 1 1=angularCriterion u v 1 1 := by
  simpa using sourceA_specialize u v 1 1

/-- Literal source premise that the slice integrals and angular tail are
finite and the denominator and tail strictly positive at every t>0. -/
def AngularData (u v:Point→ℝ) (β:ℝ) : Prop := ∀ t>0,
  lineMass (fun y=>u (1,y)) (Ioo 0 t)≠∞ ∧ lineMass (fun y=>v (1,y)) (Ioo 0 t)≠∞ ∧
  0<slicePrimitive v t ∧ sourceTailMass v β t≠∞ ∧ 0<(sourceTailMass v β t).toReal

lemma uM_sourceData {p q M:ℝ} (hp:0<p) (hpq:p≤q) (hM:0≤M) : AngularData (uM (q/p) M) (vM M) 0 := by
  intro t ht
  simpa only [sourceTail_zero,tail] using uM_angular_data hp hpq hM ht
lemma stair_sourceData : AngularData (uPhi stair) (vPhi stair) 0 := by
  intro t ht
  simpa only [sourceTail_zero,tail] using stair_angular_data ht

/-- Main unconditional theorem, including literal source A, local integrability
up to axes and every finite positive exponent pair. -/
theorem source_finite_counterexamples {p q L:ℝ} (hp:0<p) (hpq:p≤q) (hL:0≤L) :
  ∃ M:ℝ,1≤M ∧
    Weight (uM (q/p) M) ∧ Weight (vM M) ∧
    LocallyIntegrableOn (uM (q/p) M) closedQ ∧ LocallyIntegrableOn (vM M) closedQ ∧
    Homogeneous (uM (q/p) M) (2*(q/p-1)) ∧ Homogeneous (vM M) 0 ∧
    -2<2*(q/p-1) ∧ (2*(q/p-1)+2)/q=(0+2)/p ∧
    AngularData (uM (q/p) M) (vM M) 0 ∧
    A2 (uM (q/p) M) (vM M) p q ≤ C2 (uM (q/p) M) (vM M) p q ∧
    C2 (uM (q/p) M) (vM M) p q ≤ ENNReal.ofReal ((K (q/p))^(1/q)) ∧
    sourceA (uM (q/p) M) (vM M) (2*(q/p-1)) 0 p q ≠ ∞ ∧
    ENNReal.ofReal L < sourceA (uM (q/p) M) (vM M) (2*(q/p-1)) 0 p q := by
  obtain ⟨M,hM,hu,hv,hh,hh',hA,hC,hfin,hbig⟩:=finite_counterexamples hp hpq hL
  have hr:1≤q/p:=(le_div_iff₀ hp).mpr (by simpa using hpq)
  have sc:(2*(q/p-1)+2)/q=(0+2)/p := by field_simp [hp.ne',(hp.trans_le hpq).ne']; ring
  refine ⟨M,hM,hu,hv,hu.locally_integrable,hv.locally_integrable,hh,hh',by linarith,sc,
    uM_sourceData hp hpq (zero_le_one.trans hM),hA,hC,?_,?_⟩
  · rwa [sourceA_specialize]
  · rwa [sourceA_specialize]

/-- The unconditional stronger degree-zero result, with actual A=∞. -/
theorem source_infinite_counterexample :
    Weight (uPhi stair) ∧ Weight (vPhi stair) ∧
    LocallyIntegrableOn (uPhi stair) closedQ ∧ LocallyIntegrableOn (vPhi stair) closedQ ∧
    (∀ z:Point,0<uPhi stair z ∧ 0<vPhi stair z) ∧
    Homogeneous (uPhi stair) 0 ∧ Homogeneous (vPhi stair) 0 ∧
    AngularData (uPhi stair) (vPhi stair) 0 ∧
    A2 (uPhi stair) (vPhi stair) 1 1≤C2 (uPhi stair) (vPhi stair) 1 1 ∧
    C2 (uPhi stair) (vPhi stair) 1 1≤2 ∧
    sourceA (uPhi stair) (vPhi stair) 0 0 1 1=∞ := by
  obtain ⟨hu,hv,hpos,hh,hh',hA,hC,hinf⟩:=infinite_counterexample
  exact ⟨hu,hv,hu.locally_integrable,hv.locally_integrable,hpos,hh,hh',stair_sourceData,hA,hC,(sourceA_one _ _).trans hinf⟩

/-- Equation (6) in the source is not needed. A finite diagnostic at t=1
and n=5 with a_k=1−2^{−(k−1)} verifies the printed inequality's failure. -/
lemma eq6_diagnostic :
    (heightMass (fun _=>1) 2 (15/16)).toReal <
      (slicePrimitive (fun _=>1) 1) * ((0:ℝ)^3+(1/2)^3+(3/4)^3+(7/8)^3) := by
  have hw:Weight (fun _=>1) := by
    have H:=vM_weight (by norm_num : (0:ℝ)≤0)
    have he:vM 0=(fun _=>1):=by funext z; simp [vM]
    rw [←he]; exact H
  have hh:Homogeneous (fun _=>1) ((2:ℝ)-2) := by
    intro c hc z hz
    norm_num
  rw [height_mass_eq hw (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<15/16) hh]
  unfold slicePrimitive primitive mass rectangle
  rw [setLIntegral_const,volume_rect,sub_zero,sub_zero,lineMass_const,sub_zero]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_ofReal]
end
end Barza
