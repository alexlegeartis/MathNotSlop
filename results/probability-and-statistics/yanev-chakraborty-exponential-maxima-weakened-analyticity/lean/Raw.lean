import Germ
import Scale
open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace Maxima

def raw (m : ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, z => (H f z)^m
  | r+1, z => ∫ v in (0:ℝ)..z,
      ((m+r+1:ℕ):ℝ)*f (((m+r+1:ℕ):ℝ)*v)*raw m f r (z-v)

def RawId (m r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ z, 0 ≤ z → raw m f r z = (H f z)^(m+r)

theorem raw_zero (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (f : ℝ → ℝ) :
    raw m f r 0 = 0 := by
  cases r
  · simp [raw,H,zero_pow (show m≠0 by omega)]
  · simp [raw]

theorem raw_normalized {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (f : ℝ → ℝ)
    {z : ℝ} (hz : 0 ≤ z) :
    raw m f r z = z^(m+r)*down m f r z := by
  by_cases h0 : z=0
  · subst z; rw [raw_zero m hm]
    simp [zero_pow (show m+r≠0 by omega)]
  have hp : 0 < z := lt_of_le_of_ne hz (Ne.symm h0)
  induction r generalizing z with
  | zero =>
    simp only [raw, down, cube, Nat.add_zero]
    rw [avg_primitive f hp,← mul_pow]
    congr 1; field_simp
  | succ r ih =>
    let d := m+r+1
    have hc : (z * ∫ v in (0:ℝ)..1,
      (d:ℝ)*f ((d:ℝ)*(z*v))*raw m f r (z-z*v)) =
      ∫ v in (0:ℝ)..z, (d:ℝ)*f ((d:ℝ)*v)*raw m f r (z-v) := by
      simpa only [smul_eq_mul, mul_zero, mul_one] using intervalIntegral.smul_integral_comp_mul_left
        (fun v => (d:ℝ)*f ((d:ℝ)*v)*raw m f r (z-v)) (a:=0) (b:=1) z
    simp only [raw, down, mix, avg_interval, w]
    change (∫ v in (0:ℝ)..z, (d:ℝ)*f ((d:ℝ)*v)*raw m f r (z-v)) =
      z^(m+r+1)*∫ v in (0:ℝ)..1, (d:ℝ)*(1-v)^(d-1)*
        (f ((d:ℝ)*z*v)*down m f r (z*(1-v)))
    rw [← hc]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hv
    have hnv : 0 ≤ z-z*v := by nlinarith [mul_le_of_le_one_right hz hv'.2]
    have he : z-z*v=z*(1-v) := by ring
    -- At v=1 the previous raw integral is zero; otherwise use the induction.
    have hi : raw m f r (z-z*v) = (z-z*v)^(m+r)*down m f r (z-z*v) := by
      by_cases h : z-z*v=0
      · rw [h,raw_zero m hm,zero_pow (show m+r≠0 by omega),zero_mul]
      · exact ih hnv h (lt_of_le_of_ne hnv (Ne.symm h))
    dsimp only
    rw [hi,he, mul_pow, show (d:ℝ)*(z*v)=(d:ℝ)*z*v by ring,
      show d-1=m+r by omega, pow_succ z]
    ring

theorem raw_to_id {m r : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hr : RawId m r f) (A : ℝ) :
    IdAt m r f A := by
  intro z hz hza
  have h := hr z hz.le
  rw [raw_normalized hm r f hz.le] at h
  have he : (H f z)^(m+r) = z^(m+r)*cube (m+r) f z := by
    rw [cube,avg_primitive f hz,div_pow]; field_simp
  rw [he] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hz.ne') h

theorem id_to_raw {m r : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (h : ∀ A, IdAt m r f A) : RawId m r f := by
  intro z hz
  by_cases h0 : z=0
  · subst z
    rw [raw_zero m hm]
    simp [H,zero_pow (show m+r≠0 by omega)]
  have hp : 0 < z := lt_of_le_of_ne hz (Ne.symm h0)
  rw [raw_normalized hm r f hz,h z z hp le_rfl,cube,avg_primitive f hp,div_pow]
  field_simp

theorem localAE_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : b ≤ a) (h : LocalAE f g a) :
    LocalAE f g b :=
  ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hab) le_rfl) h

theorem H_congr {f g : ℝ → ℝ} {A z : ℝ} (h : LocalAE f g A)
    (hz : 0 ≤ z) (hza : z ≤ A) : H f z = H g z := by
  rw [H,H,intervalIntegral.integral_of_le hz,intervalIntegral.integral_of_le hz,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (localAE_mono hza h)

theorem raw_congr {m : ℕ} (hm : 1 ≤ m) {f g : ℝ → ℝ} {A : ℝ}
    (h : LocalAE f g A) (r : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hb : ((m+r:ℕ):ℝ)*z ≤ A) : raw m f r z = raw m g r z := by
  induction r generalizing z with
  | zero =>
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    simp only [Nat.add_zero] at hb
    simp only [raw,H_congr h hz (by nlinarith : z≤A)]
  | succ r ih =>
    let d := m+r+1
    have hd : 0 < (d:ℝ) := by positivity
    simp only [raw,intervalIntegral.integral_of_le hz,← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    have hh := pull hd hb h
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with v hv hv'
    have h1 : 0 ≤ z-v := sub_nonneg.mpr hv'.2
    have h2 : ((m+r:ℕ):ℝ)*(z-v) ≤ A := by
      have hh : ((m+r:ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast (show m+r≤d by omega)
      exact (mul_le_mul hh (sub_le_self _ hv'.1) h1 hd.le).trans hb
    rw [hv,ih h1 h2]

end Maxima
