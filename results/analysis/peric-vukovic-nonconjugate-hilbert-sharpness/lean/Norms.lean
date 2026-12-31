import Reduction
import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace PV
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal

def Good (μ : Measure ℝ) (p : ℝ) (f : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable f μ ∧ lp μ p f ≠ ∞

def Unit (μ : Measure ℝ) (p : ℝ) (f : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable f μ ∧ lp μ p f = 1

theorem Unit.good {μ : Measure ℝ} {p : ℝ} {f : ℝ → ℝ≥0∞} (hf : Unit μ p f) :
    Good μ p f := ⟨hf.1,by rw [hf.2]; simp⟩

theorem lp_pow {μ : Measure ℝ} {p : ℝ} (hp : 0<p) (f : ℝ → ℝ≥0∞) :
    (lp μ p f)^p = ∫⁻ x, (f x)^p ∂μ := by
  rw [lp,← ENNReal.rpow_mul,inv_mul_cancel₀ hp.ne',ENNReal.rpow_one]

theorem lp_int_finite {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : Good μ p f) : (∫⁻ x, (f x)^p ∂μ) ≠ ∞ := by
  rw [← lp_pow hp]
  exact (ENNReal.rpow_lt_top_of_nonneg hp.le hf.2).ne

theorem finite_ae {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : Good μ p f) : ∀ᵐ x ∂μ, f x ≠ ∞ := by
  filter_upwards [ae_lt_top' (rpow_meas hf.1 p) (lp_int_finite hp hf)] with x hx
  intro he
  rw [he, ENNReal.top_rpow_of_pos hp] at hx
  exact lt_irrefl _ hx

theorem lp_zero_ae {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hz : lp μ p f = 0) : f =ᵐ[μ] 0 := by
  have hh := lp_pow (μ:=μ) hp f
  rw [hz, ENNReal.zero_rpow_of_pos hp] at hh
  have he := (lintegral_eq_zero_iff' (rpow_meas hf p)).mp hh.symm
  filter_upwards [he] with x hx
  change (f x)^p=0 at hx
  change f x=0
  rcases ENNReal.rpow_eq_zero_iff.mp hx with h | h
  · exact h.1
  · linarith [h.2]

theorem lp_scale {μ : Measure ℝ} {p : ℝ} (hp : 0<p) (f : ℝ → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ ∞) : lp μ p (fun x => c*f x) = c*lp μ p f := by
  unfold lp
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le hc).ne,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp.ne',ENNReal.rpow_one]

noncomputable def normal (μ : Measure ℝ) (p : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) :=
  (lp μ p f)⁻¹ * f x

theorem normal_unit {μ : Measure ℝ} {p : ℝ} (hp : 0<p) {f : ℝ → ℝ≥0∞}
    (hf : Good μ p f) (hn : lp μ p f ≠ 0) : Unit μ p (normal μ p f) := by
  refine ⟨aemeasurable_const.mul hf.1,?_⟩
  unfold normal
  rw [lp_scale hp f (by simpa using hn), ENNReal.inv_mul_cancel hn hf.2]

theorem unnormal {μ : Measure ℝ} {p : ℝ} {f : ℝ → ℝ≥0∞}
    (hn : lp μ p f ≠ 0) (ht : lp μ p f ≠ ∞) (x : ℝ) :
    lp μ p f * normal μ p f x = f x := by
  unfold normal
  rw [← mul_assoc,ENNReal.mul_inv_cancel hn ht,one_mul]

theorem tri_conv {k f g : ℝ → ℝ≥0∞} (hg : ∀ᵐ v ∂volume, g v ≠ ∞) :
    tri k f g = ∫⁻ v, conv k f v * g v := by
  unfold tri conv
  apply lintegral_congr_ae
  filter_upwards [hg] with v hv
  exact lintegral_mul_const' (g v) _ hv

theorem tri_scale (k f g : ℝ → ℝ≥0∞) {c d : ℝ≥0∞}
    (hc : c ≠ ∞) (hd : d ≠ ∞) :
    tri k (fun x => c*f x) (fun x => d*g x) = c*d*tri k f g := by
  have hcd : c*d ≠ ∞ := ENNReal.mul_ne_top hc hd
  unfold tri
  rw [← lintegral_const_mul' _ _ hcd]
  apply lintegral_congr
  intro v
  rw [← lintegral_const_mul' _ _ hcd]
  apply lintegral_congr
  intro u
  change k (v-u)*(c*f u)*(d*g v) = (c*d)*(k (v-u)*f u*g v)
  ac_rfl

theorem tri_zero_f (k g : ℝ → ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : f =ᵐ[volume] 0) :
    tri k f g=0 := by
  unfold tri
  have hh (v : ℝ) : (∫⁻ u, k (v-u)*f u*g v) = 0 := by
    calc
      _ = ∫⁻ u : ℝ, (0:ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [hf] with u hu
        simp [hu]
      _ = _ := by simp
  simp [hh]

theorem tri_zero_g (k f : ℝ → ℝ≥0∞) {g : ℝ → ℝ≥0∞} (hg : g =ᵐ[volume] 0) :
    tri k f g=0 := by
  unfold tri
  calc
    _ = ∫⁻ v : ℝ, (0:ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [hg] with v hv
      simp [hv]
    _ = _ := by simp

theorem unit_exists (p : ℝ) (hp : 0<p) : ∃ f : ℝ → ℝ≥0∞, Unit volume p f := by
  let f : ℝ → ℝ≥0∞ := (Set.Icc (0:ℝ) 1).indicator (fun _ => 1)
  have hm : Measurable f := measurable_const.indicator measurableSet_Icc
  refine ⟨f,hm.aemeasurable,?_⟩
  unfold lp
  have hh : (fun x => (f x)^p) = f := by
    funext x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · simp [f,hx]
    · simp [f,hx,ENNReal.zero_rpow_of_pos hp]
  rw [hh]
  change ((∫⁻ x : ℝ, (Set.Icc (0:ℝ) 1).indicator 1 x) : ℝ≥0∞) ^ p⁻¹ = 1
  rw [lintegral_indicator_one measurableSet_Icc,Real.volume_Icc]
  norm_num

theorem conjugate_holder {q : ℝ} (hq : 1<q) : (conj q).HolderConjugate q :=
  Real.holderConjugate_iff.mpr ⟨conj_range hq,by rw [conj_inv];ring⟩

theorem dual_bound {q : ℝ} (hq : 1<q) {v g : ℝ → ℝ≥0∞}
    (hv : AEMeasurable v volume) (hg : Unit volume q g) :
    (∫⁻ x, v x*g x) ≤ lp volume (conj q) v := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (conjugate_holder hq) hv hg.1
  simp only [one_div] at hh
  change (∫⁻ x, v x*g x) ≤ lp volume (conj q) v * lp volume q g at hh
  simpa [hg.2] using hh

-- The explicit norming dual function; zero norm handled separately.
theorem norming_dual {q : ℝ} (hq : 1<q) {v : ℝ → ℝ≥0∞}
    (hv : Good volume (conj q) v) :
    ∃ g : ℝ → ℝ≥0∞, Unit volume q g ∧ (∫⁻ x, v x*g x) = lp volume (conj q) v := by
  let r := conj q
  have hr : 1<r := conj_range hq
  have hr0 : 0<r := by linarith
  have hq0 : 0<q := by linarith
  let N := lp volume r v
  by_cases hn : N = 0
  · obtain ⟨g,hg⟩ := unit_exists q hq0
    refine ⟨g,hg,?_⟩
    have hh := dual_bound hq hv.1 hg
    change (∫⁻ x, v x*g x) ≤ N at hh
    exact le_antisymm hh (by change N ≤ _; rw [hn];exact bot_le)
  · let w := normal volume r v
    have hw : Unit volume r w := normal_unit hr0 hv hn
    let g : ℝ → ℝ≥0∞ := fun x => (w x)^(r-1)
    have hrel : (r-1)*q=r := by
      have hh := (Real.holderConjugate_iff.mp (conjugate_holder hq)).2
      change r⁻¹+q⁻¹=1 at hh
      field_simp [hr0.ne',hq0.ne'] at hh
      nlinarith
    have hwint : (∫⁻ x, (w x)^r) = 1 := by rw [← lp_pow hr0 w,hw.2,ENNReal.one_rpow]
    have hg : Unit volume q g := by
      refine ⟨rpow_meas hw.1 _,?_⟩
      unfold lp g
      simp_rw [← ENNReal.rpow_mul,hrel,hwint,ENNReal.one_rpow]
    refine ⟨g,hg,?_⟩
    change (∫⁻ x, v x*g x) = N
    have hpoint (x : ℝ) : v x*g x = N*(w x)^r := by
      calc
        _ = (N*w x)*(w x)^(r-1) := by rw [unnormal hn hv.2 x]
        _ = N*((w x)^(1:ℝ)*(w x)^(r-1)) := by rw [ENNReal.rpow_one];ac_rfl
        _ = _ := by
          have hadd := ENNReal.rpow_add_of_nonneg (x:=w x) (y:=1) (z:=r-1)
            (by norm_num) (by linarith : 0 ≤ r-1)
          rw [show (1:ℝ)+(r-1)=r by ring] at hadd
          rw [← hadd]
    simp_rw [hpoint]
    rw [lintegral_const_mul' _ _ hv.2,hwint,mul_one]

end PV
