import Integration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
namespace MF
open MeasureTheory Set Filter
open scoped Topology BigOperators

theorem neg_power_tangent {x q : ℝ} (hx : 0<x) (hq : q<0) :
    1+q*(x-1)≤x^q ∧ (x≠1 → 1+q*(x-1)<x^q) := by
  rw [Real.rpow_def_of_pos hx]
  have h := Real.add_one_le_exp (Real.log x*q)
  constructor
  · have hh:=mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos hx) hq.le
    linarith
  · intro hn
    have hh:=mul_lt_mul_of_neg_right (Real.log_lt_sub_one_of_pos hx hn) hq
    linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

-- Pointwise strict negative-power Jensen proved from log x < x-1, not assumed.
theorem neg_power_Jensen {H : X→ℝ} (hM : Measurable H) {l u : ℝ} (hl : 0<l)
    (hB : ∀ x, l≤H x ∧ H x≤u) {q : ℝ} (hq : q<0) :
    0<E μ H ∧ (E μ H)^q≤E μ (fun x=>H x^q) ∧
    ((E μ H)^q=E μ (fun x=>H x^q) ↔ H=ᵐ[μ] fun _=>E μ H) := by
  have hH : Integrable H μ := Integrable.of_bound hM.aestronglyMeasurable u
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_pos (hl.trans_le (hB x).1)]; exact (hB x).2)
  have hMean : l≤E μ H := by
    rw [←E_const μ l]
    exact integral_mono (integrable_const _) hH (fun x=>(hB x).1)
  have hC : 0<E μ H := hl.trans_le hMean
  let c:=E μ H
  have hcp : 0<c^q := Real.rpow_pos_of_pos hC _
  let Y : X→ℝ:=fun x=>c^q*(1+q*(H x/c-1))
  let D : X→ℝ:=fun x=>H x^q-Y x
  have hP : Integrable (fun x=>H x^q) μ := by
    have hMeas : Measurable (fun x=>H x^q) := by fun_prop
    apply Integrable.of_bound hMeas.aestronglyMeasurable (l^q)
    filter_upwards [] with x
    have hpos:=hl.trans_le (hB x).1
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact Real.rpow_le_rpow_of_nonpos hl (hB x).1 hq.le
  have hY : Integrable Y μ := by
    unfold Y
    have hDiv : Integrable (fun x=>H x/c) μ := hH.div_const c
    exact (((integrable_const 1).add ((hDiv.sub (integrable_const 1)).const_mul q)).const_mul (c^q))
  have hDI : Integrable D μ := hP.sub hY
  have hYmean : E μ Y=c^q := by
    unfold Y E
    rw [integral_const_mul,
      integral_add (f:=fun _ : X=>1) (g:=fun x=>q*(H x/c-1)) (integrable_const _) (((hH.div_const c).sub (integrable_const 1)).const_mul q),
      integral_const_mul,integral_sub (f:=fun x=>H x/c) (g:=fun _ : X=>1) (hH.div_const c) (integrable_const _),integral_div]
    have hcne : (∫ x, H x ∂μ) ≠ 0 := hC.ne'
    simp [integral_const,measureReal_def,c,E,hcne]
  have hDmean : E μ D=E μ (fun x=>H x^q)-c^q := by
    unfold D E
    rw [integral_sub hP hY]
    exact congrArg (fun y=> (∫ x, H x^q ∂μ)-y) hYmean
  have hpoint : ∀ x, 0≤D x ∧ (H x≠c → 0<D x) := by
    intro x
    have hp : 0<H x := hl.trans_le (hB x).1
    have hh := neg_power_tangent (div_pos hp hC) hq
    rw [Real.div_rpow hp.le hC.le] at hh
    unfold D Y
    refine ⟨sub_nonneg.mpr ?_,fun hn=>sub_pos.mpr ?_⟩
    · simpa [mul_comm] using (le_div_iff₀ hcp).mp hh.1
    · have hne : H x/c≠1 := by
        intro he
        apply hn
        exact ((div_eq_iff hC.ne').mp he).trans (one_mul c)
      simpa [mul_comm] using (lt_div_iff₀ hcp).mp (hh.2 hne)
  have hDnonneg : 0≤E μ D := integral_nonneg fun x=>(hpoint x).1
  refine ⟨hC,by linarith,?_⟩
  constructor
  · intro he
    have hzero : E μ D=0 := by linarith
    have hDzero := (integral_eq_zero_iff_of_nonneg (fun x=>(hpoint x).1) hDI).1 hzero
    filter_upwards [hDzero] with x hx
    by_contra hn
    have hp := (hpoint x).2 hn
    change D x=0 at hx
    linarith
  · intro he
    have hEq : (fun x=>H x^q)=ᵐ[μ] fun _=>c^q := by filter_upwards [he] with x hx; rw [hx]
    rw [show E μ (fun x=>H x^q)=c^q by
      unfold E
      rw [integral_congr_ae hEq]
      exact E_const μ _]

theorem neg_power_Jensen_strict {H : X→ℝ} (hM : Measurable H) {l u : ℝ} (hl : 0<l)
    (hB : ∀ x, l≤H x ∧ H x≤u) {q : ℝ} (hq : q<0)
    (hn : ¬ H=ᵐ[μ] fun _=>E μ H) :
    (E μ H)^q<E μ (fun x=>H x^q) := by
  obtain ⟨_,hh,he⟩:=neg_power_Jensen (μ:=μ) hM hl hB hq
  exact lt_of_le_of_ne hh (fun h => hn (he.1 h))

-- Strict Jensen applies even without an a priori full-support topology.
theorem mean_times_inverse {H : X→ℝ} (hM : Measurable H) {l u : ℝ} (hl : 0<l)
    (hB : ∀ x, l≤H x ∧ H x≤u) :
    1≤E μ H*E μ (fun x=>1/H x) := by
  obtain ⟨hpos,hh,_⟩:=neg_power_Jensen (μ:=μ) hM hl hB (by norm_num : (-1:ℝ)<0)
  rw [Real.rpow_neg_one] at hh
  have he : (fun x=>H x^(-1:ℝ))=(fun x=>1/H x) := by funext x; rw [Real.rpow_neg_one,one_div]
  rw [he] at hh
  have h:=mul_le_mul_of_nonneg_left hh hpos.le
  rwa [mul_inv_cancel₀ hpos.ne'] at h

theorem mean_times_inverse_strict {H : X→ℝ} (hM : Measurable H) {l u : ℝ} (hl : 0<l)
    (hB : ∀ x, l≤H x ∧ H x≤u) (hn : ¬ H=ᵐ[μ] fun _=>E μ H) :
    1<E μ H*E μ (fun x=>1/H x) := by
  have hpos := (neg_power_Jensen (μ:=μ) hM hl hB (by norm_num : (-1:ℝ)<0)).1
  have hh:=neg_power_Jensen_strict (μ:=μ) hM hl hB (by norm_num : (-1:ℝ)<0) hn
  rw [Real.rpow_neg_one] at hh
  have he : (fun x=>H x^(-1:ℝ))=(fun x=>1/H x) := by funext x; rw [Real.rpow_neg_one,one_div]
  rw [he] at hh
  have h:=mul_lt_mul_of_pos_left hh hpos
  rwa [mul_inv_cancel₀ hpos.ne'] at h

#print axioms MF.neg_power_tangent
#print axioms MF.neg_power_Jensen
#print axioms MF.mean_times_inverse
