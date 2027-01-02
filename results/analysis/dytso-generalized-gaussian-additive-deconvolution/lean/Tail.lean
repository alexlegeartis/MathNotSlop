import Growth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
noncomputable section
open MeasureTheory Set Filter Topology
namespace DG
def EvenOrder (p : ℝ) : Prop := ∃ m : ℕ, p=2*(m:ℝ)
def coef (p : ℝ) : ℝ := 2*Real.Gamma (p+1)*Real.sin (Real.pi*p/2)

/-- Classical first-term Fourier asymptotic (Elkies–Odlyzko–Rush, Lemma 10(i);
    also a specialization of DLMF 2.3.20). Includes a zero coefficient for even p. -/
def TailInput : Prop :=
  ∀ p : ℝ, 2<p → Tendsto (fun t : ℝ => ((t^(p+1):ℝ):ℂ)*F p 1 (t:ℂ)) atTop (𝓝 (coef p:ℂ))

theorem coef_ne {p : ℝ} (hp : 2<p) (he : ¬ EvenOrder p) : coef p ≠ 0 := by
  unfold coef
  have H : Real.sin (Real.pi*p/2) ≠ 0 := by
    intro hs
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
    have eq : p = 2*(k:ℝ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linarith only [hk, show (2*(k:ℝ))*Real.pi=2*((k:ℝ)*Real.pi) by ring,
        show p*Real.pi=Real.pi*p by ring]
    have hn : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ (k:ℝ) by linarith [eq])
    apply he
    refine ⟨k.toNat,?_⟩
    rw [eq]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by linarith : 0<p+1)).ne') H

theorem tail_norm (A : TailInput) {p : ℝ} (hp : 2<p) :
    Tendsto (fun t : ℝ => t^(p+1)*‖F p 1 (t:ℂ)‖) atTop (𝓝 |coef p|) := by
  have H := (A p hp).norm
  rw [Complex.norm_real,Real.norm_eq_abs] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht _)]

theorem weight_lower (A : TailInput) {q b : ℝ} (hq : 2<q) (hb : 0<b) :
    Tendsto (fun t : ℝ => t^(q+1)*‖F q 1 ((b*t:ℝ):ℂ)‖ / mass q 1) atTop
      (𝓝 (|coef q| / b^(q+1) / mass q 1)) := by
  have H := ((tail_norm A hq).comp ((tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id)).div_const (b^(q+1))
  refine (H.div_const (mass q 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  change (b*t)^(q+1) * ‖F q 1 ((b*t:ℝ):ℂ)‖ / b^(q+1) / mass q 1 =
    t^(q+1)*‖F q 1 ((b*t:ℝ):ℂ)‖ / mass q 1
  rw [Real.mul_rpow hb.le ht]
  field_simp [Real.rpow_pos_of_pos hb _ |>.ne']

theorem weight_upper (A : TailInput) {p q : ℝ} (hp : 2<p) (hq : q<p) :
    Tendsto (fun t : ℝ => t^(q+1)*‖F p 1 (t:ℂ)‖ / mass p 1) atTop (𝓝 0) := by
  have H := (tail_norm A hp).mul (tendsto_rpow_neg_atTop (by linarith : 0<p-q))
  have J := H.div_const (mass p 1)
  rw [mul_zero,zero_div] at J
  refine J.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (t^(p+1)*‖F p 1 (t:ℂ)‖)*t^(-(p-q))/mass p 1 =
    t^(q+1)*‖F p 1 (t:ℂ)‖/mass p 1
  rw [mul_right_comm,←Real.rpow_add ht,show p+1+-(p-q)=q+1 by ring]

theorem unequal_tail (A : TailInput) {p q b : ℝ} (hq : 2<q) (hpq : q<p) (hb : 0<b)
    (he : ¬EvenOrder q)
    (hm : ∀ t : ℝ, ‖F q 1 ((b*t:ℝ):ℂ)/(mass q 1:ℂ)‖ ≤ ‖F p 1 (t:ℂ)/(mass p 1:ℂ)‖) : False := by
  have hp : 2<p := hq.trans hpq
  have H := le_of_tendsto_of_tendsto (weight_lower A hq hb) (weight_upper A hp hpq) ?_
  · exact (not_le_of_gt (div_pos (div_pos (abs_pos.mpr (coef_ne hq he)) (Real.rpow_pos_of_pos hb _))
      (mass_pos (by linarith : 0<q) zero_lt_one))) H
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hh := hm t
    rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (mass_pos (by linarith : 0<q) zero_lt_one),abs_of_pos (mass_pos (by linarith : 0<p) zero_lt_one)] at hh
    simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht _)

theorem tail_eventually_nonzero (A : TailInput) {p : ℝ} (hp : 2<p) (he : ¬ EvenOrder p) :
    ∀ᶠ t : ℝ in atTop, F p 1 (t:ℂ) ≠ 0 := by
  have H := (tail_norm A hp).eventually (lt_mem_nhds (abs_pos.mpr (coef_ne hp he)))
  filter_upwards [H] with t ht
  intro h
  simp [h] at ht

theorem F_decay (A : TailInput) {p : ℝ} (hp : 2<p) :
    Tendsto (fun t : ℝ => F p 1 (t:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H := (tail_norm A hp).mul (tendsto_rpow_neg_atTop (by linarith : 0<p+1))
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (t^(p+1)*‖F p 1 (t:ℂ)‖)*t^(-(p+1)) = ‖F p 1 (t:ℂ)‖
  rw [mul_right_comm,←Real.rpow_add ht,add_neg_cancel,Real.rpow_zero,one_mul]

end DG
