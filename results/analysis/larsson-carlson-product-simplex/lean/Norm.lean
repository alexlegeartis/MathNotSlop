import Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section

lemma exponent_eq_inv {d:ℝ} (hd:0≤d) : exponent d=(ENNReal.ofReal d)⁻¹ := by
  rcases hd.eq_or_lt with h|h
  · simp [←h,exponent]
  · simp [exponent,h.ne',one_div,ENNReal.ofReal_inv_of_pos h]
lemma exponent_ne_zero {d:ℝ} (hd:0≤d) : exponent d≠0 := by
  rw [exponent_eq_inv hd]; simp
lemma exponent_toReal {d:ℝ} (hd:0≤d) : (exponent d).toReal=1/d := by
  rcases hd.eq_or_lt with h|h
  · simp [←h,exponent]
  · simp [exponent,h.ne',h.le]
lemma exponent_mul {d a:ℝ} (hd:0≤d) (ha:0<a) :
    exponent d * ENNReal.ofReal a=exponent (d/a) := by
  rw [exponent_eq_inv hd,exponent_eq_inv (div_nonneg hd ha.le),ENNReal.ofReal_div_of_pos ha,div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (by simp [ha])) (Or.inl ENNReal.ofReal_ne_top),inv_inv]

variable {α:Type*} [MeasurableSpace α] {μ:Measure α}
lemma L_real (d:ℝ) (μ:Measure α) (f:α→ℝ≥0) : L d μ f=eLpNorm (fun x=>(f x:ℝ)) (exponent d) μ := by
  unfold L
  apply eLpNorm_congr_enorm_ae
  exact Eventually.of_forall (fun x=>by simp [enorm,Real.norm_of_nonneg (f x).2])
lemma L_mono {d:ℝ} {f g:α→ℝ≥0} (h:∀ x,f x≤g x) : L d μ f≤L d μ g := by
  unfold L
  apply eLpNorm_mono_enorm
  intro x; exact ENNReal.coe_le_coe.mpr (h x)
lemma L_mono_ae {d:ℝ} {f g:α→ℝ≥0} (h:f≤ᵐ[μ]g) : L d μ f≤L d μ g := by
  unfold L
  apply eLpNorm_mono_enorm_ae
  filter_upwards [h] with x hx; exact ENNReal.coe_le_coe.mpr hx
lemma L_congr {d:ℝ} {f g:α→ℝ≥0} (h:∀ x,f x=g x) : L d μ f=L d μ g := by rw [show f=g from funext h]
lemma L_restrict {d:ℝ} {f:α→ℝ≥0} {E:Set α} (h:MeasurableSet E) :
    L d (μ.restrict E) f=L d μ (E.indicator f) := by
  rw [L_real,L_real,←eLpNorm_indicator_eq_eLpNorm_restrict h]
  congr 1; funext x; by_cases hx:x∈E <;> simp [hx]
lemma L_restrict_le {d:ℝ} {f:α→ℝ≥0} (E:Set α) : L d (μ.restrict E) f≤L d μ f := by
  rw [L_real,L_real]; exact eLpNorm_restrict_le (fun x=>(f x:ℝ)) (exponent d) μ E
lemma L_indicator {d:ℝ} (hd:0≤d) {E:Set α} (hE:MeasurableSet E) (hμ:μ E≠0) (c:ℝ≥0) :
    L d μ (indic E c)=(c:ℝ≥0∞)*(μ E)^d := by
  rw [L_real,show (fun x=>(indic E c x:ℝ))=E.indicator (fun _=>(c:ℝ)) by
    funext x; by_cases hx:x∈E <;> simp [indic,hx]]
  rw [eLpNorm_indicator_const' hE hμ (exponent_ne_zero hd),exponent_toReal hd]
  simp [one_div,enorm,Real.norm_of_nonneg c.2]
lemma L_integral {d:ℝ} (hd:0<d) (f:α→ℝ≥0) :
    L d μ f=(∫⁻ x, (f x:ℝ≥0∞)^(1/d) ∂μ)^d := by
  unfold L
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (exponent_ne_zero hd.le) (by simp [exponent,hd.ne']),exponent_toReal hd.le]
  simp [one_div,enorm]
lemma L_pow {d a:ℝ} (hd:0≤d) (ha:0<a) (f:α→ℝ≥0) :
    L d μ (powF f a)=(L (d/a) μ f)^a := by
  unfold L powF
  rw [←exponent_mul hd ha,←eLpNorm_enorm_rpow f ha]
  apply eLpNorm_congr_enorm_ae
  filter_upwards with x
  simp [enorm,ENNReal.coe_rpow_of_nonneg _ ha.le]
lemma L_mul {a b:ℝ} (ha:0≤a) (hb:0≤b) {f g:α→ℝ≥0} (hf:Measurable f) (hg:Measurable g) :
    L (a+b) μ (mulF f g) ≤ L a μ f * L b μ g := by
  haveI : ENNReal.HolderTriple (exponent a) (exponent b) (exponent (a+b)) := ⟨by
    simp only [exponent_eq_inv ha, exponent_eq_inv hb, exponent_eq_inv (add_nonneg ha hb),inv_inv]
    rw [ENNReal.ofReal_add ha hb]⟩
  simp only [L_real,mulF,NNReal.coe_mul]
  have hf' : Measurable (fun x=>(f x:ℝ)) := hf.coe_nnreal_real
  have hg' : Measurable (fun x=>(g x:ℝ)) := hg.coe_nnreal_real
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (μ:=μ) (p:=exponent a) (q:=exponent b) (r:=exponent (a+b))
    hf'.aestronglyMeasurable hg'.aestronglyMeasurable (fun x y:ℝ=>x*y) 1 (Eventually.of_forall (fun _=>by simp))
lemma L_sup_bound {f:α→ℝ≥0} {H:ℝ≥0} : Bound 0 μ f H ↔ ∀ᵐ x ∂μ, f x≤H := by
  unfold Bound L exponent
  simp only [if_pos rfl,eLpNorm_exponent_top,eLpNormEssSup]
  constructor
  · intro h
    have he := (ae_le_essSup (μ:=μ) (f:=fun a=>‖f a‖ₑ))
    filter_upwards [he] with x hx
    simpa [enorm] using hx.trans h
  · intro h
    refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
    filter_upwards [h] with x hx
    exact ENNReal.coe_le_coe.mpr hx

lemma measurable_mulF {f g:α→ℝ≥0} (hf:Measurable f) (hg:Measurable g) : Measurable (mulF f g) := hf.mul hg
lemma measurable_powF {f:α→ℝ≥0} (hf:Measurable f) {a:ℝ} (ha:0≤a) : Measurable (powF f a) :=
  (NNReal.continuous_rpow_const ha).measurable.comp hf
lemma measurable_indic {E:Set α} (hE:MeasurableSet E) (c:ℝ≥0) : Measurable (indic E c) := measurable_const.indicator hE
lemma mulF_indic {E:Set α} {f:α→ℝ≥0} {c:ℝ≥0} : mulF f (indic E c) = E.indicator (fun x=>f x*c) := by
  funext x; by_cases h:x∈E <;> simp [mulF,indic,h]
lemma L_const_mul {d:ℝ} {f:α→ℝ≥0} (c:ℝ≥0) : L d μ (fun x=>c*f x)≤(c:ℝ≥0∞)*L d μ f := by
  simp only [L_real,NNReal.coe_mul]
  simpa [enorm,Real.norm_of_nonneg c.2,Pi.smul_def,smul_eq_mul] using
    (eLpNorm_const_smul_le (c:=(c:ℝ)) (f:=fun x=>(f x:ℝ)) (p:=exponent d) (μ:=μ))

end
end Carlson
