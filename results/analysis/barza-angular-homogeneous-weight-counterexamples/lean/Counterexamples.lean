import Angular
import Infinite
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

/-- Actual source angular functions for the deg β=0 specialization. -/
def slicePrimitive (w:Point→ℝ) : ℝ→ℝ := primitive (fun y=>w (1,y))
def angularCriterion (u v:Point→ℝ) (p q:ℝ) : ℝ≥0∞ :=
  angular (slicePrimitive u) (slicePrimitive v) (tail (slicePrimitive v)) p q

lemma uM_slicePrimitive (r M:ℝ) : slicePrimitive (uM r M)=UM r M := by
  funext t
  exact primitive_congr t (fun y hy=>uM_slice hy.1)
lemma vM_slicePrimitive (M:ℝ) : slicePrimitive (vM M)=VM M := by
  funext t
  exact primitive_congr t (fun y hy=>vM_slice hy.1)
lemma uStair_slicePrimitive : slicePrimitive (uPhi stair)=US := by
  funext t
  exact primitive_congr t (fun y hy=>uStair_slice hy.1)
lemma vStair_slicePrimitive : slicePrimitive (vPhi stair)=VS := by
  funext t
  exact primitive_congr t (fun y hy=>vStair_slice hy.1)

/-- Finite, positive weights on Q with finite integrals on each bounded square. -/
def Weight (w:Point→ℝ) : Prop := Measurable w ∧ (∀ z∈Q,0<w z) ∧ SquareFinite w

lemma Weight.integrable_square {w:Point→ℝ} (hw:Weight w) {R:ℝ} (hR:0<R) : IntegrableOn w (rectangle R R) := by
  have hnon : 0 ≤ᵐ[volume.restrict (rectangle R R)] w := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (rectangle R R) from measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact (hw.2.1 z ⟨hz.1.1,hz.2.1⟩).le
  exact ⟨hw.1.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnon).mpr (lt_top_iff_ne_top.mpr (hw.2.2 R hR))⟩

lemma uM_weight {r M:ℝ} (hr:1≤r) (hM:0≤M) : Weight (uM r M) :=
  ⟨measurable_uM hr,fun _ hz=>uM_pos hM hz,uM_squareFinite hr hM⟩
lemma vM_weight {M:ℝ} (hM:0≤M) : Weight (vM M) :=
  ⟨measurable_vM M,fun z _=>zero_lt_one.trans_le (vM_ge_one hM z),vM_squareFinite hM⟩
lemma uStair_weight : Weight (uPhi stair) :=
  ⟨measurable_uPhi stair_meas,fun z _=>zero_lt_one.trans_le (uPhi_ge_one stair_one z),uStair_squareFinite⟩
lemma vStair_weight : Weight (vPhi stair) :=
  ⟨measurable_vPhi stair_meas,fun z _=>zero_lt_one.trans_le (vPhi_ge_one stair_one z),vStair_squareFinite⟩

/-- The full family: for every fixed source pair of exponents, uniform rectangle
and all-domain tests, yet arbitrarily large finite angular tests. -/
theorem finite_counterexamples {p q L:ℝ} (hp:0<p) (hpq:p≤q) (hL:0≤L) :
    ∃ M:ℝ,1≤M ∧
      Weight (uM (q/p) M) ∧ Weight (vM M) ∧
      Homogeneous (uM (q/p) M) (2*(q/p-1)) ∧ Homogeneous (vM M) 0 ∧
      A2 (uM (q/p) M) (vM M) p q ≤ C2 (uM (q/p) M) (vM M) p q ∧
      C2 (uM (q/p) M) (vM M) p q ≤ ENNReal.ofReal ((K (q/p))^(1/q)) ∧
      angularCriterion (uM (q/p) M) (vM M) p q ≠ ∞ ∧
      ENNReal.ofReal L < angularCriterion (uM (q/p) M) (vM M) p q := by
  obtain ⟨M,hM,hfin,hbig⟩:=angular_unbounded_family hp hpq hL
  have hm:0≤M:=zero_le_one.trans hM
  have hr:1≤q/p:=(le_div_iff₀ hp).mpr (by simpa using hpq)
  refine ⟨M,hM,uM_weight hr hm,vM_weight hm,uM_homogeneous _ _,vM_homogeneous _,A2_le_C2 _ _ _ _,C2_uM_bound hp hpq hm,?_,?_⟩
  · simpa only [angularCriterion,uM_slicePrimitive,vM_slicePrimitive,JM] using hfin
  · simpa only [angularCriterion,uM_slicePrimitive,vM_slicePrimitive,JM] using hbig

/-- A fixed strictly positive pair with A=∞ and bounded C₂ at p=q=1. -/
theorem infinite_counterexample :
    Weight (uPhi stair) ∧ Weight (vPhi stair) ∧
    (∀ z:Point,0<uPhi stair z ∧ 0<vPhi stair z) ∧
    Homogeneous (uPhi stair) 0 ∧ Homogeneous (vPhi stair) 0 ∧
    A2 (uPhi stair) (vPhi stair) 1 1≤C2 (uPhi stair) (vPhi stair) 1 1 ∧
    C2 (uPhi stair) (vPhi stair) 1 1≤2 ∧
    angularCriterion (uPhi stair) (vPhi stair) 1 1=∞ := by
  refine ⟨uStair_weight,vStair_weight,fun z=>⟨zero_lt_one.trans_le (uPhi_ge_one stair_one z),zero_lt_one.trans_le (vPhi_ge_one stair_one z)⟩,
     uPhi_homogeneous _,vPhi_homogeneous _,A2_le_C2 _ _ _ _,stair_C2_bound,?_⟩
  simpa only [angularCriterion,uStair_slicePrimitive,vStair_slicePrimitive,JS] using stair_angular_top
end
end Barza
