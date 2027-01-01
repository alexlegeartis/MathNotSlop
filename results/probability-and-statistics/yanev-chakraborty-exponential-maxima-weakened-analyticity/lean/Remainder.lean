import Jet
import Dilation
import Ceiling
open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace Maxima

def H (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, h t

def CScale (d : ℕ) : ℝ := ((d:ℝ)+1)/2

def BoundC (d : ℕ) : ℝ := 2*d/(1-CScale d/d)^(d-1)

def Cut (d : ℕ) : ℕ := max 2 (⌈Real.log (BoundC d)/Real.log (CScale d)⌉₊-1)

theorem scale_props {d : ℕ} (hd : 1 < d) :
    1 < CScale d ∧ CScale d < d ∧ 0 < (1-CScale d/d)^(d-1) := by
  have hh : (1:ℝ)<d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by linarith
  have hl : 1 < CScale d := by unfold CScale; linarith
  have hu : CScale d < d := by unfold CScale; linarith
  exact ⟨hl,hu,pow_pos (sub_pos.mpr ((div_lt_one hdp).mpr hu)) _⟩

theorem cutoff_bound {d : ℕ} (hd : 1 < d) :
    BoundC d ≤ CScale d^(Cut d+1) :=
  MaximaThreshold.cutoff (scale_props hd).1 (le_max_right _ _)

theorem cutoff_ge (d : ℕ) : 2 ≤ Cut d := le_max_left _ _

theorem avg_primitive (h : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    avg (fun v => h (z*v)) = H h z / z := by
  rw [avg_interval, intervalIntegral.integral_comp_mul_left h hz.ne', smul_eq_mul, mul_zero, mul_one]
  rw [H]; ring

theorem sum_last {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {h : ℝ → ℝ}
    (hh : Continuous h) {A z : ℝ}
    (hn : ∀ t ∈ Icc (0:ℝ) A, 0 ≤ h t)
    (hz : 0 ≤ z) (hb : ((m+r+1:ℕ):ℝ)*z ≤ A) :
    mix (m+r+1) (fun v => h ((m+r+1:ℕ)*z*v)) ≤ sumCoord m h (r+1) z := by
  rw [sumCoord]
  apply mix_mono (hh.comp ((continuous_const.mul continuous_const).mul continuous_id))
      ((hh.comp ((continuous_const.mul continuous_const).mul continuous_id)).add
        ((sum_cont m r hh).comp (continuous_const.mul (continuous_const.sub continuous_id))))
  intro v hv
  have hp := prev_arg (m:=m) (r:=r) hz hb hv
  exact le_add_of_nonneg_right (sum_nonneg hm hh hn r hp.1 hp.2)

theorem weight_lower {d : ℕ} (hd : 1 < d) {h : ℝ → ℝ}
    (hh : Continuous h) {A z : ℝ} (hz : 0 < z) (hb : (d:ℝ)*z ≤ A)
    (hn : ∀ t ∈ Icc (0:ℝ) A, 0 ≤ h t) :
    (1-CScale d/d)^(d-1) * H h (CScale d*z) / z ≤
      mix d (fun v => h ((d:ℝ)*z*v)) := by
  have hdp : 0 < (d:ℝ) := by positivity
  let c := CScale d
  let a := c/d
  let W := (1-a)^(d-1)
  have hc := scale_props hd
  have ha0 : 0 < a := div_pos (by linarith [hc.1]) hdp
  have ha1 : a < 1 := (div_lt_one hdp).2 hc.2.1
  let q := fun v : ℝ => w d v * h ((d:ℝ)*z*v)
  have hq : Continuous q := (w_cont d).mul (hh.comp ((continuous_const.mul continuous_const).mul continuous_id))
  have hnon (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ h ((d:ℝ)*z*v) := by
    exact hn _ ⟨mul_nonneg (mul_nonneg hdp.le hz.le) hv.1, (mul_le_of_le_one_right (mul_nonneg hdp.le hz.le) hv.2).trans hb⟩
  have hbound : ∫ v in (0:ℝ)..a, (d:ℝ)*W*h ((d:ℝ)*z*v) ≤ ∫ v in (0:ℝ)..a, q v := by
    apply intervalIntegral.integral_mono_on ha0.le
      ((continuous_const.mul (hh.comp ((continuous_const.mul continuous_const).mul continuous_id))).intervalIntegrable _ _)
      (hq.intervalIntegrable _ _)
    intro v hv
    have hv1 : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans ha1.le⟩
    have hp : W ≤ (1-v)^(d-1) := pow_le_pow_left₀ (sub_nonneg.mpr ha1.le) (by linarith [hv.2]) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hdp.le) (hnon v hv1)
  have htail : 0 ≤ ∫ v in a..1, q v := intervalIntegral.integral_nonneg ha1.le
    (fun v hv => mul_nonneg (w_nonneg d ⟨ha0.le.trans hv.1,hv.2⟩)
       (hnon v ⟨ha0.le.trans hv.1,hv.2⟩))
  have hwhole := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hq.intervalIntegrable 0 a) (hq.intervalIntegrable a 1)
  have hcomp := intervalIntegral.integral_comp_mul_left h (show (d:ℝ)*z ≠ 0 by positivity)
      (a:=0) (b:=a)
  have haeq : (d:ℝ)*z*a = c*z := by dsimp [a]; field_simp
  rw [mul_zero,haeq,smul_eq_mul] at hcomp
  rw [intervalIntegral.integral_const_mul, hcomp] at hbound
  have e : (d:ℝ)*W*(((d:ℝ)*z)⁻¹*H h (c*z)) = W*H h (c*z)/z := by field_simp
  change _ ≤ ∫ v in 0..a, q v at hbound
  change (d:ℝ)*W*(((d:ℝ)*z)⁻¹*H h (c*z)) ≤ _ at hbound
  rw [e] at hbound
  change W*H h (c*z)/z ≤ avg q
  rw [avg_interval,← hwhole]
  linarith

theorem dilation_step {m : ℕ} (hm : 1 ≤ m) (r : ℕ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {l u A : ℝ} (hl : 0 < l)
    (hbox : ∀ t ∈ Icc (0:ℝ) A, l ≤ g t ∧ g t ≤ f t ∧ f t ≤ u)
    (eqf : IdAt m (r+1) f A) (eqg : IdAt m (r+1) g A)
    (hrat : u^(m+r) ≤ 2*l^(m+r))
    {z : ℝ} (hz : 0 < z) (hb : ((m+r+1:ℕ):ℝ)*z ≤ A) :
    H (fun t=>f t-g t) (CScale (m+r+1)*z) ≤
      BoundC (m+r+1)*H (fun t=>f t-g t) z := by
  let d := m+r+1
  let h := fun t => f t-g t
  have hh := hf.sub hg
  have hd : 1 < d := by omega
  have hn : ∀ t ∈ Icc (0:ℝ) A, 0 ≤ h t := fun t ht => sub_nonneg.mpr (hbox t ht).2.1
  have hdp : (0:ℝ)<d := by positivity
  have h1d : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hzA : z ≤ A := by change (d:ℝ)*z ≤ A at hb; nlinarith
  have hin := down_diff hm hf hg hl.le hbox (r+1) hz.le hb
  have hcu := cube_diff hf hg (show 1 ≤ d by omega) hl.le hbox hz.le hzA
  have hs := sum_last hm r hh hn hz.le hb
  have hw := weight_lower hd hh hz hb hn
  have heq : down m f (r+1) z-down m g (r+1) z = cube d f z-cube d g z := by
    rw [eqf z hz hzA,eqg z hz hzA]; rfl
  change l^(d-1)*sumCoord m h (r+1) z ≤ _ ∧ _ at hin
  have hpw : 0 ≤ l^(d-1) := pow_nonneg hl.le _
  have hpl : 0 < l^(d-1) := pow_pos hl _
  have hco := mul_le_mul_of_nonneg_left (hw.trans hs) hpw
  have hineq := (((hco.trans hin.1).trans_eq heq).trans hcu.2)
  change l^(d-1)*((1-CScale d/d)^(d-1)*H h (CScale d*z)/z) ≤
    u^(d-1)*((d:ℝ)*avg (fun v=>h (z*v))) at hineq
  rw [avg_primitive h hz] at hineq
  have hH : 0 ≤ H h z := intervalIntegral.integral_nonneg hz.le
    (fun v hv => hn v ⟨hv.1,hv.2.trans hzA⟩)
  have hr : u^(d-1) ≤ 2*l^(d-1) := by simpa [d] using hrat
  have hineq' := hineq.trans (mul_le_mul_of_nonneg_right hr
      (mul_nonneg hdp.le (div_nonneg hH hz.le)))
  have he := mul_le_mul_of_nonneg_right hineq' hz.le
  have hwpos := (scale_props hd).2.2
  change H h (CScale d*z) ≤ (2*(d:ℝ)/(1-CScale d/d)^(d-1))*H h z
  have hh2 : l^(d-1)*((1-CScale d/d)^(d-1)*H h (CScale d*z)) ≤
      l^(d-1)*(2*(d:ℝ)*H h z) := by
    apply (div_le_div_iff_of_pos_right hz).mp
    convert hineq' using 1 <;> ring
  have hh3 := (mul_le_mul_iff_right₀ hpl).mp hh2
  calc
    H h (CScale d*z) ≤ (2*(d:ℝ)*H h z)/(1-CScale d/d)^(d-1) := by
      exact (le_div_iff₀ hwpos).2 (by simpa only [mul_comm] using hh3)
    _ = _ := by ring

end Maxima
