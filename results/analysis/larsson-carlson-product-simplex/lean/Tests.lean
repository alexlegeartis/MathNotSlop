import Normalize
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type*} [MeasurableSpace α]

/-- The constant-on-a-set test gives the necessary scaled level bound for
any finite, nonnull set on which both endpoint weights equal one. -/
lemma indicator_test {p:Params} {μ:Measure α} {w:Weights α} {A:ℝ≥0}
    (h:TestBound p μ w A) {E:Set α} (hE:MeasurableSet E)
    (ht:μ E≠0) (hfin:μ E≠∞) {c:ℝ≥0} (hw:∀ x∈E,c≤w.w x)
    (h0:∀ x∈E,w.w0 x=1) (h1:∀ x∈E,w.w1 x=1) :
    c*(μ E).toNNReal^p.dq≤A := by
  let t:ℝ≥0 := (μ E).toNNReal
  have tco : (t:ℝ≥0∞)=μ E := ENNReal.coe_toNNReal hfin
  have tp : 0<t := by apply pos_iff_ne_zero.mpr; intro hz; apply ht; rw [←tco,hz,ENNReal.coe_zero]
  let f:=indic E 1
  have hf : Measurable f := measurable_indic hE 1
  have fe0 : mulF w.w0 f=f := by funext x; by_cases hx:x∈E <;> simp [mulF,f,indic,hx,h0 x]
  have fe1 : mulF w.w1 f=f := by funext x; by_cases hx:x∈E <;> simp [mulF,f,indic,hx,h1 x]
  have b0 : Bound p.d0 μ (mulF w.w0 f) (t^p.d0) := by
    unfold Bound; rw [fe0,L_indicator p.d0_nonneg hE ht,ENNReal.coe_one,one_mul,←tco,ENNReal.coe_rpow_of_nonneg _ p.d0_nonneg]
  have b1 : Bound p.d1 μ (mulF w.w1 f) (t^p.d1) := by
    unfold Bound; rw [fe1,L_indicator p.d1_nonneg hE ht,ENNReal.coe_one,one_mul,←tco,ENNReal.coe_rpow_of_nonneg _ p.d1_nonneg]
  have low : L p.d μ (indic E c)≤L p.d μ (mulF w.w f) := by
    apply L_mono; intro x; by_cases hx:x∈E
    · simpa [f,mulF,indic,hx] using hw x hx
    · simp [f,mulF,indic,hx]
  have hb := h f hf (t^p.d0) (t^p.d1) (NNReal.rpow_pos tp) (NNReal.rpow_pos tp) b0 b1
  unfold Bound at hb
  have hh:=low.trans hb
  rw [L_indicator p.d_nonneg hE ht,←tco,←ENNReal.coe_rpow_of_nonneg _ p.d_nonneg,←ENNReal.coe_mul,ENNReal.coe_le_coe] at hh
  rw [←NNReal.rpow_mul,←NNReal.rpow_mul,mul_assoc,←NNReal.rpow_add tp.ne'] at hh
  have eqd : p.d=p.dq+(p.d0*p.θ+p.d1*(1-p.θ)) := by unfold Params.dq; ring
  rw [eqd,NNReal.rpow_add tp.ne',←mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (NNReal.rpow_pos tp)

/-- A universal ordinary positive bound cannot dominate arbitrary powers n^δ. -/
lemma rpow_unbounded {δ:ℝ} (hd:0<δ) (C:ℝ) : ∃ n:ℕ, C<((n:ℝ)+1)^δ := by
  have h : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact ((tendsto_rpow_atTop hd).comp h).eventually (eventually_gt_atTop C) |>.exists
lemma exp_unbounded {δ:ℝ} (hd:0<δ) (C:ℝ) : ∃ n:ℕ, C<(2:ℝ)^((n:ℝ)*δ) := by
  have h : Tendsto (fun n:ℕ=>(n:ℝ)*δ) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  exact ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1:ℝ)<2)).comp h).eventually (eventually_gt_atTop C) |>.exists

end
end Carlson
