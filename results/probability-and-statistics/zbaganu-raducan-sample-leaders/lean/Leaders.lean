import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
namespace LeadersScalar
lemma tangent {h r d : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (he : r ≤ h+d) (j : ℕ) : r^(j+1) ≤ h^(j+1)+(j+1:ℝ)*d*r^j := by
  by_cases hle : r ≤ h
  · exact (pow_le_pow_left₀ hr hle _).trans (le_add_of_nonneg_right (by positivity))
  have hhr := le_of_not_ge hle
  induction j with
  | zero => simpa using he
  | succ j ih =>
    calc
      r^(j+1+1) ≤ r^(j+1)*(h+d) := by rw [pow_succ r (j+1)]; gcongr
      _ ≤ (h^(j+1)+(j+1:ℝ)*d*r^j)*h + r^(j+1)*d := by
        rw [mul_add]; gcongr
      _ ≤ h^(j+1)*h + (j+1:ℝ)*d*r^j*r + r^(j+1)*d := by
        rw [add_mul]; gcongr
      _ = _ := by push_cast; ring
lemma sandwich {p q h : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hh : 0 ≤ h) (he : p+q-1 ≤ h) (j : ℕ) :
    p^(j+1)*q^(j+1) - (j+1:ℝ)*((1-p)*p^j)*((1-q)*q^j) ≤ h^(j+1) := by
  have ht := tangent hh (mul_nonneg hp hq) (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'))
    (by nlinarith) j
  rw [mul_pow,mul_pow] at ht
  linarith
lemma geom {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (m : ℕ) :
    (m+1:ℝ)*(1-s)*s^m ≤ 1-s^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_right ih hs
    have t := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=m+1) hs hu) (sub_nonneg.mpr hu)
    rw [pow_succ s (m+1),pow_succ s m]
    rw [pow_succ s m] at h t
    linarith only [h,t]
lemma splitMoment {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (m l : ℕ) :
    (m+1:ℝ)*((1-s)*s^(m+l)) ≤ s^l := by
  rw [pow_add,← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((geom hs hu m).trans (sub_le_self _ (by positivity)))
lemma moment {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, p x ≤ 1) (m l : ℕ)
    (hi : Integrable (fun x => (1-p x)*p x^(m+l)) μ)
    (hj : Integrable (fun x => p x^l) μ)
    (bound : (l+1:ℝ)*(∫ x, p x^l ∂μ) ≤ 1) :
    (l+1:ℝ)*((m+1:ℝ)*(∫ x, (1-p x)*p x^(m+l) ∂μ)) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) bound
  rw [← integral_const_mul]
  exact integral_mono (hi.const_mul _) hj (fun x => splitMoment (hp x) (hu x) m l)
end LeadersScalar
