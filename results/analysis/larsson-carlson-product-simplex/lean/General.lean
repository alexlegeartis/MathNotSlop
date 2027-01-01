import Shell
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type} [MeasurableSpace α]

lemma TestBound.restrict {p:Params} {μ:Measure α} {w:Weights α} {A:ℝ≥0}
    (h:TestBound p μ w A) {S:Set α} (hS:MeasurableSet S) : TestBound p (μ.restrict S) w A := by
  intro f hf H0 H1 h0 h1 b0 b1
  have B := h (S.indicator f) (hf.indicator hS) H0 H1 h0 h1
    (by unfold Bound at *; rw [restrict_mul_indicator hS]; exact b0)
    (by unfold Bound at *; rw [restrict_mul_indicator hS]; exact b1)
  unfold Bound at *
  rwa [restrict_mul_indicator hS] at B

lemma finite_support_restriction {μ:Measure α} {d:ℝ} (hd:0<d)
    {f:α→ℝ≥0} (hf:Measurable f) {g:α→ℝ≥0} (hg:Measurable g)
    (pg:∀ x,0<g x) {H:ℝ≥0} (B:Bound d μ (mulF g f) H) :
    ∃ S:Set α, MeasurableSet S ∧ (∀ x∉S,f x=0) ∧ SigmaFinite (μ.restrict S) := by
  let u := fun x=>(mulF g f x:ℝ)
  have hu : Measurable u := (measurable_mulF hg hf).coe_nnreal_real
  have hLp : MemLp u (exponent d) μ := by
    refine ⟨hu.aestronglyMeasurable,?_⟩
    unfold Bound at B
    rw [L_real] at B
    exact B.trans_lt ENNReal.coe_lt_top
  have hft : FinStronglyMeasurable u μ :=
    hLp.finStronglyMeasurable_of_stronglyMeasurable hu.stronglyMeasurable (exponent_ne_zero hd.le)
      (by simp [exponent,hd.ne'])
  obtain ⟨S,hS,hzero,hσ⟩ := hft.exists_set_sigmaFinite
  refine ⟨S,hS,?_,hσ⟩
  intro x hx
  have h := hzero x hx
  simp only [u,mulF,NNReal.coe_mul,mul_eq_zero] at h
  exact NNReal.coe_eq_zero.mp (h.resolve_left (by exact_mod_cast (pg x).ne'))

lemma test_from_local {p:Params} {μ:Measure α} {w:Weights α} {A:ℝ≥0}
    (hp:0<p.d0 ∨ 0<p.d1)
    (h:∀ S:Set α, MeasurableSet S → SigmaFinite (μ.restrict S) → TestBound p (μ.restrict S) w A) :
    TestBound p μ w A := by
  intro f hf H0 H1 h0 h1 b0 b1
  have hel : ∃ S:Set α, MeasurableSet S ∧ (∀ x∉S,f x=0) ∧ SigmaFinite (μ.restrict S) := by
    rcases hp with hp0|hp1
    · exact finite_support_restriction hp0 hf w.mw0 w.pos0 b0
    · exact finite_support_restriction hp1 hf w.mw1 w.pos1 b1
  obtain ⟨S,hS,hz,hσ⟩:=hel
  have e : S.indicator f=f := by
    funext x; by_cases hx:x∈S <;> simp [hx,hz x]
  have B := h S hS hσ f hf H0 H1 h0 h1
    (by unfold Bound at *; rw [←restrict_mul_indicator hS,e]; exact b0)
    (by unfold Bound at *; rw [←restrict_mul_indicator hS,e]; exact b1)
  unfold Bound at *
  rwa [←restrict_mul_indicator hS,e] at B

/-- All sigma-finite measurable restrictions are tested with a single constant. -/
def LocalWeak (p:Params) (μ:Measure α) (w:Weights α) : Prop :=
  ∃ K:ℝ≥0, ∀ S:Set α, MeasurableSet S → SigmaFinite (μ.restrict S) →
    WeakBound p.dq (densityMeasure p (μ.restrict S) w) (weakB p w) K

def LocalShell (p:Params) (μ:Measure α) (w:Weights α) : Prop :=
  ∃ M:ℝ≥0, ∀ S:Set α, MeasurableSet S → SigmaFinite (μ.restrict S) →
    ShellBound p (μ.restrict S) w M

theorem unequal_general (rp:RearrangePrior) (p:Params) (μ:Measure α)
    (w:Weights α) (hn:p.d0≠p.d1) : Holds p μ w ↔ LocalWeak p μ w := by
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A,fun S hS hσ=>?_⟩
    letI : SigmaFinite (μ.restrict S) := hσ
    letI : SigmaFinite (densityMeasure p (μ.restrict S) w) := by unfold densityMeasure; infer_instance
    exact weak_necessity ((weak_normalize_const p (μ.restrict S) w hn A).1 (hA.restrict hS))
  · rintro ⟨K,hK⟩
    have hp : 0<p.d0 ∨ 0<p.d1 := by by_contra! h; exact hn (by linarith [p.d0_nonneg,p.d1_nonneg])
    rcases lt_or_gt_of_ne hn with hl|hg
    · refine ⟨K*weakConstant (swap p),test_from_local hp (fun S hS hσ=>?_ )⟩
      letI : SigmaFinite (μ.restrict S) := hσ
      letI : SigmaFinite (densityMeasure p (μ.restrict S) w) := by unfold densityMeasure; infer_instance
      apply (weak_normalize_const p (μ.restrict S) w hn _).2
      apply swap_unit_const
      apply weak_suff_ordered_const rp (show (swap p).d1<(swap p).d0 from hl)
      rw [swap_dq]; exact hK S hS hσ
    · refine ⟨K*weakConstant p,test_from_local hp (fun S hS hσ=>?_ )⟩
      letI : SigmaFinite (μ.restrict S) := hσ
      letI : SigmaFinite (densityMeasure p (μ.restrict S) w) := by unfold densityMeasure; infer_instance
      exact (weak_normalize_const p (μ.restrict S) w hn _).2
        (weak_suff_ordered_const rp hg (weakB_measurable p w) (hK S hS hσ))

theorem equal_general_finite (mp:BanachMultiplierPrior) (p:Params) (μ:Measure α)
    (w:Weights α) (he:p.d0=p.d1) (hp:0<p.d0) : Holds p μ w ↔ LocalShell p μ w := by
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A*(2:ℝ≥0)^(p.θ*(1-p.θ)),fun S hS hσ=>?_⟩
    letI : SigmaFinite (μ.restrict S) := hσ
    exact equal_necessity_const mp p (μ.restrict S) w he A
      ((shell_normalize_const p (μ.restrict S) w A).1 (hA.restrict hS))
  · rintro ⟨M,hM⟩
    have hd : 0<p.d := by linarith [equal_recip p he,p.dq_nonneg]
    obtain ⟨C,hC⟩ := equal_suff_pos_uniform (α:=α) p he hd
    refine ⟨M*C,test_from_local (Or.inl hp) (fun S hS hσ=>?_ )⟩
    exact (shell_normalize_const p (μ.restrict S) w _).2 (hC (μ.restrict S) w M (hM S hS hσ))

lemma equal_necessity_inf (p:Params) (μ:Measure α) (w:Weights α) (h0:p.d0=0) (h1:p.d1=0)
    (A:ℝ≥0) (hA:TestBound p μ (shellWeights p w) A) :
    ShellBound p μ w (A*(2:ℝ≥0)^(p.θ*(1-p.θ))) := by
  intro m
  let E := shell w m
  let f : α→ℝ≥0 := fun _=>1
  have hE := shell_measurable w m
  have hf : Measurable f := measurable_const
  have hB : Bound 0 (μ.restrict E) f 1 := L_sup_bound.mpr (Eventually.of_forall (fun _=>le_rfl))
  obtain ⟨b0,b1⟩:=upper_norm (p:=p) (w:=w) (m:=m) hB
  have eq0 := restrict_mul_indicator (μ:=μ) hE p.d0 (shellWeights p w).w0 f
  have eq1 := restrict_mul_indicator (μ:=μ) hE p.d1 (shellWeights p w).w1 f
  have eqT := restrict_mul_indicator (μ:=μ) hE p.d (shellWeights p w).w f
  have H := hA (E.indicator f) (hf.indicator hE) (C0 p m) (C1 p m)
    (C0_pos p m) (C1_pos p m)
    (by unfold Bound at *; rw [eq0,h0]; simpa using b0)
    (by unfold Bound at *; rw [eq1,h1]; simpa using b1)
  unfold Bound at *
  rw [eqT] at H
  have e : mulF (shellWeights p w).w f=B p w := by funext x; simp [mulF,shellWeights,f]
  have ed : p.dq=p.d := by simp [Params.dq,h0,h1]
  rw [e] at H
  rw [ed]
  refine H.trans_eq ?_
  congr 1
  rw [mul_assoc,C_product]

theorem equal_general_infinite (p:Params) (μ:Measure α) (w:Weights α) (h0:p.d0=0) (h1:p.d1=0) :
    Holds p μ w ↔ ShellTest p μ w := by
  have he := h0.trans h1.symm
  rw [shell_normalize p μ w]
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨_,equal_necessity_inf p μ w h0 h1 A hA⟩
  · rintro ⟨M,hM⟩
    rcases p.d_nonneg.eq_or_lt with h|h
    · exact equal_suff_zero p μ w he h.symm hM
    · exact equal_suff_pos p μ w he h hM
end
end Carlson
