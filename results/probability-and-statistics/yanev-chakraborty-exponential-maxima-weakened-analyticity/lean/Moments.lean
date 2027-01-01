import Beta
import Locality
open MeasureTheory Set
noncomputable section
namespace Maxima

def moment (m k : ℕ) : ℕ → ℝ
  | 0 => (m:ℝ)/(k+1)
  | r+1 => let d := m+r+1
      (d:ℝ)^k * mix d (fun v => v^k) + (d:ℝ)/((d:ℝ)+k) * moment m k r

theorem moment_lower {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ((m+r:ℕ):ℝ)/((k:ℝ)+1) ≤ moment m k r := by
  induction r with
  | zero => simp [moment]
  | succ r ih =>
    let d := m+r+1
    have hd : 1 < d := by omega
    have hp : (0:ℝ)<(d:ℝ)+k := by positivity
    have hq : (0:ℝ)<(k:ℝ)+1 := by positivity
    have h := moment_step_strict d k hd hk
    have h' := mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ (d:ℝ)/((d:ℝ)+k))
    change (d:ℝ)/((k:ℝ)+1) ≤ (d:ℝ)^k * mix d (fun v=>v^k) +
      (d:ℝ)/((d:ℝ)+k)*moment m k r
    have he : (d:ℝ)/((d:ℝ)+k) + (d:ℝ)/((d:ℝ)+k)*((m+r:ℕ):ℝ)/((k:ℝ)+1)
        = (d:ℝ)/((k:ℝ)+1) := by
      field_simp
      simp only [d, Nat.cast_add, Nat.cast_one]; ring
    rw [← he, mul_div_assoc]
    exact add_le_add h.le h'

theorem moment_strict {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ((m+r+1:ℕ):ℝ)/((k:ℝ)+1) < moment m k (r+1) := by
  let d := m+r+1
  have hd : 1 < d := by omega
  have hp : (0:ℝ)<(d:ℝ)+k := by positivity
  have hq : (0:ℝ)<(k:ℝ)+1 := by positivity
  have h := moment_step_strict d k hd hk
  have h' := mul_le_mul_of_nonneg_left (moment_lower hm hk r)
      (by positivity : 0 ≤ (d:ℝ)/((d:ℝ)+k))
  change (d:ℝ)/((k:ℝ)+1) < (d:ℝ)^k * mix d (fun v=>v^k) +
      (d:ℝ)/((d:ℝ)+k)*moment m k r
  have he : (d:ℝ)/((d:ℝ)+k) + (d:ℝ)/((d:ℝ)+k)*((m+r:ℕ):ℝ)/((k:ℝ)+1)
        = (d:ℝ)/((k:ℝ)+1) := by
    field_simp
    simp only [d, Nat.cast_add, Nat.cast_one]; ring
  rw [← he, mul_div_assoc]
  exact add_lt_add_of_lt_of_le h h'

theorem sum_pow {m : ℕ} (hm : 1 ≤ m) (k r : ℕ) (a z : ℝ) :
    sumCoord m (fun t => a*t^k) r z = a*z^k*moment m k r := by
  induction r generalizing z with
  | zero =>
    simp only [sumCoord, moment, mul_pow]
    simp_rw [← mul_assoc a]
    rw [avg_mul, avg_pow]
    ring
  | succ r ih =>
    let d := m+r+1
    have hd : 0 < d := by omega
    simp only [sumCoord, moment, ih]
    change mix d (fun v => a*((d:ℝ)*z*v)^k +
        a*(z*(1-v))^k*moment m k r) =
        a*z^k*((d:ℝ)^k*mix d (fun v=>v^k) + (d:ℝ)/((d:ℝ)+k)*moment m k r)
    rw [show (fun v : ℝ => a*((d:ℝ)*z*v)^k +
        a*(z*(1-v))^k*moment m k r) =
        (fun v => (a*z^k*(d:ℝ)^k)*v^k +
          (a*z^k*moment m k r)*(1-v)^k) by
          ext v; simp only [mul_pow]; ring]
    rw [mix_add d (by fun_prop) (by fun_prop), mix_mul, mix_mul, mix_pow_right d k hd]
    ring

theorem sum_mono {m : ℕ} (hm : 1 ≤ m) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {A : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) A, f t ≤ g t) (r : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hb : ((m+r:ℕ):ℝ)*z ≤ A) :
    sumCoord m f r z ≤ sumCoord m g r z := by
  induction r generalizing z with
  | zero =>
    simp only [sumCoord]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply avg_mono (hf.comp (continuous_const.mul continuous_id))
      (hg.comp (continuous_const.mul continuous_id))
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    simp only [Nat.add_zero] at hb
    intro v hv
    apply h
    exact ⟨mul_nonneg hz hv.1, (mul_le_of_le_one_right hz hv.2).trans (by nlinarith)⟩
  | succ r ih =>
    simp only [sumCoord]
    apply mix_mono
    · exact (hf.comp ((continuous_const.mul continuous_const).mul continuous_id)).add
        ((sum_cont m r hf).comp (continuous_const.mul (continuous_const.sub continuous_id)))
    · exact (hg.comp ((continuous_const.mul continuous_const).mul continuous_id)).add
        ((sum_cont m r hg).comp (continuous_const.mul (continuous_const.sub continuous_id)))
    · intro v hv
      have ha := new_arg (m:=m) (r:=r) hz hb hv
      have hp := prev_arg (m:=m) (r:=r) hz hb hv
      exact add_le_add (h _ ha) (ih hp.1 hp.2)

theorem sum_nonneg {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : Continuous f)
    {A : ℝ} (h : ∀ t ∈ Icc (0:ℝ) A, 0 ≤ f t) (r : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hb : ((m+r:ℕ):ℝ)*z ≤ A) :
    0 ≤ sumCoord m f r z := by
  have he := sum_mono hm (show Continuous (fun t : ℝ => (0:ℝ)*t^0) by fun_prop)
      hf (fun t ht => by simpa using h t ht) r hz hb
  rw [sum_pow hm 0 r 0 z] at he
  simpa using he

end Maxima
