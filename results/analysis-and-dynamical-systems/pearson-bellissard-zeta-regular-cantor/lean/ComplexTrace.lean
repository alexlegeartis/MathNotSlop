import RankZeta
import Residue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

def traceComplex (x : ℕ→Ray) (s t : ℝ) (τ : Choice x s) (f : Ray→ℂ) : ℂ :=
  ∑' v : Vertex,(f (τ.plus v)+f (τ.minus v))*((weight x s v)^t:ℝ)

theorem traceComplex_sum {x : ℕ→Ray} {s t : ℝ} (hs : 0<s) (ht : s<t)
    (τ : Choice x s) (f : Ray→ℂ) (hf : Continuous f) :
  Summable (fun v : Vertex=>(f (τ.plus v)+f (τ.minus v))*((weight x s v)^t:ℝ)) := by
  obtain ⟨M,hM⟩:=(isCompact_univ.image hf.norm).bddAbove
  have hb (y : Ray) : ‖f y‖≤M := hM ⟨y,mem_univ _,rfl⟩
  apply (((weight_abscissa x hs t).mpr ht).mul_left (2*M)).of_norm_bounded
  intro v
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (weight_pos x s v) t)]
  exact mul_le_mul_of_nonneg_right ((norm_add_le ..).trans (by linarith [hb (τ.plus v),hb (τ.minus v)]))
    (Real.rpow_nonneg (weight_pos x s v).le _)

theorem traceComplex_re {x : ℕ→Ray} {s t : ℝ} (hs : 0<s) (ht : s<t)
    (τ : Choice x s) (f : Ray→ℂ) (hf : Continuous f) :
    (traceComplex x s t τ f).re=trace x s t τ (fun y=>(f y).re) := by
  unfold traceComplex trace
  rw [Complex.re_tsum (traceComplex_sum hs ht τ f hf)]
  congr 1; funext v
  simp [Complex.mul_re]

theorem traceComplex_im {x : ℕ→Ray} {s t : ℝ} (hs : 0<s) (ht : s<t)
    (τ : Choice x s) (f : Ray→ℂ) (hf : Continuous f) :
    (traceComplex x s t τ f).im=trace x s t τ (fun y=>(f y).im) := by
  unfold traceComplex trace
  rw [Complex.im_tsum (traceComplex_sum hs ht τ f hf)]
  congr 1; funext v
  simp [Complex.mul_im]

theorem complex_residue_trace {ν : Measure Ray} [IsProbabilityMeasure ν] {x : ℕ→Ray} {s : ℝ}
    (hs : 0<s) (hx : GenericSequence ν x) (τ : Choice x s) (f : Ray→ℂ) (hf : Continuous f) :
    Tendsto (fun t=>(↑(t-s):ℂ)*traceComplex x s t τ f) (𝓝[>]s) (𝓝 ((↑(2*s):ℂ)*(∫ y,f y ∂ν))) := by
  have hfr : Continuous (fun y=>(f y).re) := Complex.continuous_re.comp hf
  have hfi : Continuous (fun y=>(f y).im) := Complex.continuous_im.comp hf
  have hfr' := residue_trace AbelBridge.residue_one hs hx τ _ hfr
  have hfi' := residue_trace AbelBridge.residue_one hs hx τ _ hfi
  have h : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have he : ((↑(2*s * (∫ y,(f y).re ∂ν)):ℂ)+(↑(2*s * (∫ y,(f y).im ∂ν)):ℂ)*Complex.I)
      =(↑(2*s):ℂ)*(∫ y,f y ∂ν) := by
    have hh := integral_re_add_im h
    change ((↑(∫ y,(f y).re ∂ν):ℂ)+(↑(∫ y,(f y).im ∂ν):ℂ)*Complex.I)=∫ y,f y ∂ν at hh
    rw [←hh]
    push_cast
    ring
  rw [←he]
  have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hfr').add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hfi').mul_const Complex.I)
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change s<t at ht
  apply Complex.ext
  · simp [Complex.mul_re,traceComplex_re hs ht τ f hf]
  · simp [Complex.mul_im,traceComplex_im hs ht τ f hf]

theorem complex_trace_limit {ν : Measure Ray} [IsProbabilityMeasure ν] {x : ℕ→Ray} {s : ℝ}
    (hs : 0<s) (hx : GenericSequence ν x) (τ : Choice x s) (f : Ray→ℂ) (hf : Continuous f) :
    Tendsto (fun t=>traceComplex x s t τ f/(spectralZeta x s t:ℂ)) (𝓝[>]s) (𝓝 (∫ y,f y ∂ν)) := by
  have h1 := complex_residue_trace hs hx τ f hf
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp (spectral_residue AbelBridge.residue_one x hs)
  have he : (↑(2*s):ℂ)≠0 := by exact_mod_cast mul_ne_zero (by norm_num : (2:ℝ)≠0) hs.ne'
  have h3 := h1.div h2 he
  rw [mul_comm (↑(2*s):ℂ),mul_div_cancel_right₀ _ he] at h3
  apply h3.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change s<t at ht
  change (↑(t-s):ℂ)*traceComplex x s t τ f / (↑((t-s)*spectralZeta x s t):ℂ) = _
  rw [Complex.ofReal_mul]
  have hh : (↑(t-s):ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr ht.ne'
  rw [mul_div_mul_left _ _ hh]
#print axioms complex_residue_trace
#print axioms complex_trace_limit
end
end PB
