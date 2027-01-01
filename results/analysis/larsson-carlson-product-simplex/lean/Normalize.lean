import Norm
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type*} [MeasurableSpace α]

lemma measurable_pow_any {f:α→ℝ≥0} (hf:Measurable f) (a:ℝ) : Measurable (powF f a) := by
  by_cases ha:0≤a
  · exact measurable_powF hf ha
  · have h : powF f a=fun x=>(f x^(-a))⁻¹ := by funext x; simp [powF,←NNReal.rpow_neg]
    rw [h]; exact (measurable_powF hf (by linarith)).inv

def geom (p:Params) (w:Weights α) (x:α) : ℝ≥0 := w.w0 x^p.θ*w.w1 x^(1-p.θ)
lemma geom_pos (p:Params) (w:Weights α) (x:α) : 0<geom p w x := by
  unfold geom; exact mul_pos (NNReal.rpow_pos (w.pos0 x)) (NNReal.rpow_pos (w.pos1 x))
lemma geom_measurable (p:Params) (w:Weights α) : Measurable (geom p w) :=
  (measurable_pow_any w.mw0 _).mul (measurable_pow_any w.mw1 _)
lemma B_measurable (p:Params) (w:Weights α) : Measurable (B p w) := w.mw.div (geom_measurable p w)
lemma ratio_pos (w:Weights α) (x:α) : 0<ratio w x := div_pos (w.pos0 x) (w.pos1 x)
lemma ratio_measurable (w:Weights α) : Measurable (ratio w) := w.mw0.div w.mw1
lemma shell_measurable (w:Weights α) (m:ℤ) : MeasurableSet (shell w m) :=
  by
  unfold shell
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const (ratio_measurable w).coe_nnreal_real
  · exact measurableSet_lt ((ratio_measurable w).coe_nnreal_real) measurable_const
lemma geom_B (p:Params) (w:Weights α) (x:α) : B p w x*geom p w x=w.w x := by
  unfold B; change (w.w x/geom p w x)*geom p w x=w.w x
  exact div_mul_cancel₀ _ (geom_pos p w x).ne'
lemma geom_ratio0 (p:Params) (w:Weights α) (x:α) :
    ratio w x^(1-p.θ)*geom p w x=w.w0 x := by
  unfold ratio geom
  rw [NNReal.div_rpow]
  have he : w.w0 x^(1-p.θ)*w.w0 x^p.θ=w.w0 x := by
    rw [←NNReal.rpow_add (w.pos0 x).ne']; simp
  calc
    _ = (w.w0 x^(1-p.θ)*w.w0 x^p.θ)*(w.w1 x^(1-p.θ)/w.w1 x^(1-p.θ)) := by ring
    _ = _ := by rw [he,div_self (NNReal.rpow_pos (p:=1-p.θ) (w.pos1 x)).ne',mul_one]
lemma geom_ratio1 (p:Params) (w:Weights α) (x:α) :
    ratio w x^(-p.θ)*geom p w x=w.w1 x := by
  unfold ratio geom
  rw [NNReal.div_rpow,NNReal.rpow_neg,NNReal.rpow_neg]
  have h0 := NNReal.rpow_pos (p:=p.θ) (w.pos0 x)
  have h1 := NNReal.rpow_pos (p:=p.θ) (w.pos1 x)
  calc
    _ = w.w1 x^p.θ*w.w1 x^(1-p.θ) := by field_simp [h0.ne',h1.ne']
    _ = _ := by rw [←NNReal.rpow_add (w.pos1 x).ne',show p.θ+(1-p.θ)=1 by ring]; simp

/-- A positive measurable rescaling is a bijection of admissible test functions.
The three identities can use different measures/exponents without any change in A. -/
lemma transfer {p:Params} {μ ν:Measure α} {w v:Weights α} {S:α→ℝ≥0}
    (hS:Measurable S) (hpS:∀ x,0<S x)
    (h0:∀ f:α→ℝ≥0, Measurable f → L p.d0 ν (mulF v.w0 (mulF S f))=L p.d0 μ (mulF w.w0 f))
    (h1:∀ f:α→ℝ≥0, Measurable f → L p.d1 ν (mulF v.w1 (mulF S f))=L p.d1 μ (mulF w.w1 f))
    (ht:∀ f:α→ℝ≥0, Measurable f → L p.d ν (mulF v.w (mulF S f))=L p.d μ (mulF w.w f)) :
    ∀ A:ℝ≥0, TestBound p μ w A↔TestBound p ν v A := by
  intro A
  constructor
  · intro hb f hf H0 H1 hH0 hH1 b0 b1
    let g : α→ℝ≥0 := fun x=>f x/S x
    have hg : Measurable g := hf.div hS
    have he : mulF S g=f := by funext x; unfold mulF g; rw [mul_comm,div_mul_cancel₀ _ (hpS x).ne']
    unfold Bound at *
    have b0' := h0 g hg; rw [he] at b0'
    have b1' := h1 g hg; rw [he] at b1'
    have ht' := ht g hg; rw [he] at ht'
    rw [ht']
    exact hb g hg H0 H1 hH0 hH1 (by unfold Bound; rwa [←b0']) (by unfold Bound; rwa [←b1'])
  · intro hb f hf H0 H1 hH0 hH1 b0 b1
    unfold Bound at *
    rw [←ht f hf]
    exact hb (mulF S f) (hS.mul hf) H0 H1 hH0 hH1 (by unfold Bound; rwa [h0 f hf]) (by unfold Bound; rwa [h1 f hf])

def shellWeights (p:Params) (w:Weights α) : Weights α where
  w := B p w
  w0 := powF (ratio w) (1-p.θ)
  w1 := powF (ratio w) (-p.θ)
  mw := B_measurable p w
  mw0 := measurable_pow_any (ratio_measurable w) _
  mw1 := measurable_pow_any (ratio_measurable w) _
  pos0 := fun x=>NNReal.rpow_pos (ratio_pos w x)
  pos1 := fun x=>NNReal.rpow_pos (ratio_pos w x)
lemma shell_normalize_const (p:Params) (μ:Measure α) (w:Weights α) (A:ℝ≥0) :
    TestBound p μ w A ↔ TestBound p μ (shellWeights p w) A := by
  apply transfer (S:=geom p w) (geom_measurable p w) (geom_pos p w)
  · intro f hf; apply L_congr; intro x; simp only [mulF,shellWeights,powF,←mul_assoc,geom_ratio0]
  · intro f hf; apply L_congr; intro x; simp only [mulF,shellWeights,powF,←mul_assoc,geom_ratio1]
  · intro f hf; apply L_congr; intro x; simp only [mulF,shellWeights,←mul_assoc,geom_B]

lemma shell_normalize (p:Params) (μ:Measure α) (w:Weights α) :
    Holds p μ w ↔ Holds p μ (shellWeights p w) := exists_congr (shell_normalize_const p μ w)

/-- Exact change of measure for the actual norm, including infinity. -/
lemma L_density {μ:Measure α} {D f:α→ℝ≥0} (hD:Measurable D) (pD:∀ x,0<D x)
    (hf:Measurable f) {d:ℝ} (hd:0≤d) :
    L d (μ.withDensity fun x=>(D x:ℝ≥0∞)) f=L d μ (mulF (powF D d) f) := by
  rcases hd.eq_or_lt with he|he
  · rw [←he]
    unfold L exponent
    simp only [if_pos rfl,eLpNorm_exponent_top,eLpNormEssSup]
    have eq : mulF (powF D 0) f=f := by funext x; simp [mulF,powF]
    rw [eq]
    apply le_antisymm
    · exact essSup_mono_measure (withDensity_absolutelyContinuous μ _)
    · exact essSup_mono_measure (withDensity_absolutelyContinuous' hD.coe_nnreal_ennreal.aemeasurable
        (Eventually.of_forall (fun x=>by simpa using (pD x).ne')))
  · rw [L_integral he,L_integral he]
    rw [lintegral_withDensity_eq_lintegral_mul μ hD.coe_nnreal_ennreal
      (g:=fun x=>(f x:ℝ≥0∞)^(1/d)) (show Measurable (fun x=>(f x:ℝ≥0∞)^(1/d)) from
      ENNReal.continuous_rpow_const.measurable.comp hf.coe_nnreal_ennreal)]
    congr 1
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply,mulF,powF,ENNReal.coe_mul,ENNReal.coe_rpow_of_nonneg _ he.le,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr he.le),←ENNReal.rpow_mul]
    rw [show d*(1/d)=1 by field_simp,ENNReal.rpow_one]

def density (p:Params) (w:Weights α) : α→ℝ≥0 := powF (ratio w) (1/(p.d0-p.d1))
def densityMeasure (p:Params) (μ:Measure α) (w:Weights α) : Measure α := μ.withDensity fun x=>(density p w x:ℝ≥0∞)
def weakB (p:Params) (w:Weights α) : α→ℝ≥0 := mulF (B p w) (powF (density p w) (-p.dq))
lemma density_pos (p:Params) (w:Weights α) (x:α) : 0<density p w x := NNReal.rpow_pos (ratio_pos w x)
lemma density_measurable (p:Params) (w:Weights α) : Measurable (density p w) := measurable_pow_any (ratio_measurable w) _
lemma weakB_measurable (p:Params) (w:Weights α) : Measurable (weakB p w) :=
  (B_measurable p w).mul (measurable_pow_any (density_measurable p w) _)

def unitWeights (b:α→ℝ≥0) (hb:Measurable b) : Weights α where
  w := b
  w0 := fun _=>1
  w1 := fun _=>1
  mw := hb
  mw0 := measurable_const
  mw1 := measurable_const
  pos0 := fun _=>zero_lt_one
  pos1 := fun _=>zero_lt_one

def scale (p:Params) (w:Weights α) : α→ℝ≥0 := mulF (geom p w) (powF (density p w) (-(p.θ*p.d0+(1-p.θ)*p.d1)))
lemma scale_pos (p:Params) (w:Weights α) (x:α) : 0<scale p w x :=
  mul_pos (geom_pos p w x) (NNReal.rpow_pos (density_pos p w x))
lemma scale_measurable (p:Params) (w:Weights α) : Measurable (scale p w) :=
  (geom_measurable p w).mul (measurable_pow_any (density_measurable p w) _)
lemma density_ratio (p:Params) (w:Weights α) (h:p.d0≠p.d1) (x:α) (a:ℝ) :
    density p w x^((p.d0-p.d1)*a)=ratio w x^a := by
  unfold density powF
  rw [←NNReal.rpow_mul,show 1/(p.d0-p.d1)*((p.d0-p.d1)*a)=a by field_simp [sub_ne_zero.mpr h]]
lemma scale0 (p:Params) (w:Weights α) (h:p.d0≠p.d1) (x:α) :
    density p w x^p.d0*scale p w x=w.w0 x := by
  unfold scale mulF powF
  rw [mul_left_comm,←NNReal.rpow_add (density_pos p w x).ne',show p.d0+-(p.θ*p.d0+(1-p.θ)*p.d1)=(p.d0-p.d1)*(1-p.θ) by ring,density_ratio p w h]
  rw [mul_comm]; exact geom_ratio0 p w x
lemma scale1 (p:Params) (w:Weights α) (h:p.d0≠p.d1) (x:α) :
    density p w x^p.d1*scale p w x=w.w1 x := by
  unfold scale mulF powF
  rw [mul_left_comm,←NNReal.rpow_add (density_pos p w x).ne',show p.d1+-(p.θ*p.d0+(1-p.θ)*p.d1)=(p.d0-p.d1)*(-p.θ) by ring,density_ratio p w h]
  rw [mul_comm]; exact geom_ratio1 p w x
lemma scaleT (p:Params) (w:Weights α) (x:α) : density p w x^p.d*(weakB p w x*scale p w x)=w.w x := by
  unfold weakB scale mulF powF
  calc
    _ = (B p w x*geom p w x)*(density p w x^p.d*density p w x^(-p.dq)*
      density p w x^(-(p.θ*p.d0+(1-p.θ)*p.d1))) := by ring
    _ = _ := by rw [geom_B,←NNReal.rpow_add (density_pos p w x).ne',←NNReal.rpow_add (density_pos p w x).ne']; simp [Params.dq]
lemma weak_normalize_const (p:Params) (μ:Measure α) (w:Weights α) (h:p.d0≠p.d1) (A:ℝ≥0) :
    TestBound p μ w A↔TestBound p (densityMeasure p μ w) (unitWeights (weakB p w) (weakB_measurable p w)) A := by
  apply transfer (S:=scale p w) (scale_measurable p w) (scale_pos p w)
  · intro f hf
    unfold densityMeasure
    rw [L_density (density_measurable p w) (density_pos p w) (f:=mulF (unitWeights (weakB p w) (weakB_measurable p w)).w0 (mulF (scale p w) f))
      (measurable_mulF measurable_const (measurable_mulF (scale_measurable p w) hf)) p.d0_nonneg]
    apply L_congr; intro x; simp only [mulF,unitWeights,powF,one_mul,←mul_assoc,scale0 p w h]
  · intro f hf
    unfold densityMeasure
    rw [L_density (density_measurable p w) (density_pos p w) (f:=mulF (unitWeights (weakB p w) (weakB_measurable p w)).w1 (mulF (scale p w) f))
      (measurable_mulF measurable_const (measurable_mulF (scale_measurable p w) hf)) p.d1_nonneg]
    apply L_congr; intro x; simp only [mulF,unitWeights,powF,one_mul,←mul_assoc,scale1 p w h]
  · intro f hf
    unfold densityMeasure
    rw [L_density (density_measurable p w) (density_pos p w) (f:=mulF (unitWeights (weakB p w) (weakB_measurable p w)).w (mulF (scale p w) f))
      (measurable_mulF (weakB_measurable p w) (measurable_mulF (scale_measurable p w) hf)) p.d_nonneg]
    apply L_congr; intro x; simp only [mulF,unitWeights,powF,←mul_assoc]; rw [mul_assoc (density p w x^p.d),scaleT]


lemma weak_normalize (p:Params) (μ:Measure α) (w:Weights α) (h:p.d0≠p.d1) :
    Holds p μ w↔Holds p (densityMeasure p μ w) (unitWeights (weakB p w) (weakB_measurable p w)) :=
    exists_congr (weak_normalize_const p μ w h)

end
end Carlson
