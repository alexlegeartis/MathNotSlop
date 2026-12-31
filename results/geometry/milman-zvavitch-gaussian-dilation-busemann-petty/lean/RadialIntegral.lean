import Witness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section

/-- All positive, continuous, radial decreasing densities on [0,∞).
The extension to the real line is continuous, and restrictions of
monotonicity and positivity are only on the physical half-line. -/
structure Density where
  f : ℝ→ℝ
  cont : Continuous f
  pos : ∀ t≥0, 0<f t
  anti : AntitoneOn f (Ici 0)

def primitive (k:ℕ) (f:ℝ→ℝ) (r:ℝ) : ℝ := ∫ t in 0..r, f t*t^k

theorem primitive_cont {k:ℕ} {f:ℝ→ℝ} (hf:Continuous f) :
    Continuous (primitive k f) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  exact ((hf.mul (continuous_id.pow k)).integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt

theorem primitive_diff {k:ℕ} {f:ℝ→ℝ} (hf:Continuous f) (a b:ℝ) :
    primitive k f b-primitive k f a=∫ t in a..b,f t*t^k := by
  unfold primitive
  have hc:Continuous (fun t:ℝ=>f t*t^k):=hf.mul (continuous_id.pow k)
  linarith [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 a) (hc.intervalIntegrable (μ:=volume) a b)]

theorem pow_int (k:ℕ) (a b:ℝ) :
    (∫ t in a..b,t^k)=(b^(k+1)-a^(k+1))/((k:ℝ)+1) := by
  exact integral_pow k

theorem constant_primitive (k:ℕ) (c r:ℝ) : primitive k (fun _=>c) r=c*r^(k+1)/((k:ℝ)+1) := by
  unfold primitive
  rw [intervalIntegral.integral_const_mul,pow_int]
  rw [zero_pow (Nat.succ_ne_zero _),sub_zero]
  ring

/-- Power increments detect order of nonnegative radii. -/
theorem power_order {m:ℕ} (hm:0<m) {l k:ℝ} (hl:0≤l) (hk:0≤k) :
    l^m≤k^m ↔ l≤k := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (pow_lt_pow_left₀ (lt_of_not_ge hn) hk hm.ne')
  · intro h
    exact pow_le_pow_left₀ hl h _

/-- Exact interval comparison, with the sign of the reversed interval
handled by orienting it from the smaller radius to the larger. -/
theorem weighted_interval {m:ℕ} (φ:Density) {l k a:ℝ} (hl:0≤l) (hk:0≤k) (ha:0≤a)
    (hlo:l<k→k≤a) (hhi:k<l→a≤k) :
    φ.f a*(k^(m+1)-l^(m+1))/((m:ℝ)+1) ≤ primitive m φ.f k-primitive m φ.f l := by
  rw [primitive_diff φ.cont]
  have hc:Continuous (fun t:ℝ=>φ.f t*t^m):=φ.cont.mul (continuous_id.pow m)
  have hc' : Continuous (fun t:ℝ=>φ.f a*t^m):=continuous_const.mul (continuous_id.pow _)
  by_cases h:l<k
  · have hh:=intervalIntegral.integral_mono_on h.le (hc'.intervalIntegrable (μ:=volume) l k) (hc.intervalIntegrable (μ:=volume) l k)
      (fun x hx=>mul_le_mul_of_nonneg_right (φ.anti (show x∈Ici 0 from hl.trans hx.1) ha (hx.2.trans (hlo h))) (pow_nonneg (hl.trans hx.1) _))
    rw [intervalIntegral.integral_const_mul,pow_int m l k] at hh
    calc
      _=φ.f a*((k^(m+1)-l^(m+1))/((m:ℝ)+1)):=by ring
      _≤_:=hh
  · have hkl:k≤l:=le_of_not_gt h
    rcases hkl.lt_or_eq with h'|he
    · have hh:=intervalIntegral.integral_mono_on h'.le (hc.intervalIntegrable (μ:=volume) k l) (hc'.intervalIntegrable (μ:=volume) k l)
        (fun x hx=>mul_le_mul_of_nonneg_right (φ.anti ha (show x∈Ici 0 from hk.trans hx.1) ((hhi h').trans hx.1)) (pow_nonneg (hk.trans hx.1) _))
      rw [intervalIntegral.integral_const_mul,pow_int m k l] at hh
      rw [intervalIntegral.integral_symm k l]
      calc
        _= -(φ.f a*((l^(m+1)-k^(m+1))/((m:ℝ)+1))):=by ring
        _≤_:=neg_le_neg hh
    · subst k
      simp

/-- Upper bound on the next-power increment with a uniform error δ.
No derivative-under-the-integral assumption is needed. -/
theorem volume_interval {m:ℕ} {l k δ:ℝ} (hl:0≤l) (hk:0≤k) (hd:|k-l|≤δ) :
    primitive (m+1) (fun _=>1) k-primitive (m+1) (fun _=>1) l ≤
      (l*(k^(m+1)-l^(m+1))+δ*|k^(m+1)-l^(m+1)|)/((m:ℝ)+1) := by
  rw [primitive_diff continuous_const]
  simp only [one_mul]
  have hc:Continuous (fun t:ℝ=>t^(m+1)):=continuous_id.pow _
  by_cases h:l≤k
  · have hp:0≤k^(m+1)-l^(m+1):=sub_nonneg.mpr (pow_le_pow_left₀ hl h _)
    rw [abs_of_nonneg hp]
    have hu : Continuous (fun t:ℝ=>(l+δ)*t^m):=continuous_const.mul (continuous_id.pow _)
    have hh:=intervalIntegral.integral_mono_on h (hc.intervalIntegrable (μ:=volume) l k) (hu.intervalIntegrable (μ:=volume) l k)
      (fun x hx=>by rw [pow_succ,mul_comm (x^m) x]; exact mul_le_mul_of_nonneg_right (by linarith [hx.2, (abs_le.mp hd).2]) (pow_nonneg (hl.trans hx.1) _))
    rw [intervalIntegral.integral_const_mul,pow_int m l k] at hh
    calc
      _≤_:=hh
      _=_:=by ring
  · have h':k≤l:=le_of_not_ge h
    have hp:k^(m+1)-l^(m+1)≤0:=sub_nonpos.mpr (pow_le_pow_left₀ hk h' _)
    rw [abs_of_nonpos hp]
    have hu:Continuous (fun t:ℝ=>(l-δ)*t^m):=continuous_const.mul (continuous_id.pow _)
    have hh:=intervalIntegral.integral_mono_on h' (hu.intervalIntegrable (μ:=volume) k l) (hc.intervalIntegrable (μ:=volume) k l)
      (fun x hx=>by rw [pow_succ,mul_comm (x^m) x]; exact mul_le_mul_of_nonneg_right (by linarith [hx.1,(abs_le.mp hd).1]) (pow_nonneg (hk.trans hx.1) _))
    rw [intervalIntegral.integral_const_mul,pow_int m k l] at hh
    rw [intervalIntegral.integral_symm k l]
    calc
      _≤_:=neg_le_neg hh
      _=_:=by ring

/-- The same sign separation works on truncation by a radial ball.
When the cutoff is ≥ a, the positive increments are unchanged and
negative increments can only become less negative; when <a, all
negative increments disappear and positives are nonnegative. -/
theorem trunc_interval {m:ℕ} (hm:0<m) {l k a R:ℝ} (hl:0≤l) (hk:0≤k) (hR:0≤R)
    (hlo:l<k→k≤a) (hhi:k<l→a≤k) :
    (if a≤R then k^m-l^m else 0) ≤ (min R k)^m-(min R l)^m := by
  by_cases h:a≤R
  · rw [if_pos h]
    by_cases hkl:l≤k
    · rcases hkl.lt_or_eq with h' | he
      · have hkR:k≤R:=(hlo h').trans h
        rw [min_eq_right hkR,min_eq_right (hkl.trans hkR)]
      · simp [he]
    · have h':k≤l:=le_of_not_ge hkl
      by_cases hkR:k≤R
      · rw [min_eq_right hkR]
        have hp: (min R l)^m≤l^m:=pow_le_pow_left₀ (le_min hR hl) (min_le_right ..) _
        linarith
      · have he:R≤k:=le_of_not_ge hkR
        rw [min_eq_left he,min_eq_left (he.trans h')]
        have hp:k^m≤l^m:=pow_le_pow_left₀ hk h' _
        linarith
  · rw [if_neg h]
    have ha:R<a:=lt_of_not_ge h
    by_cases hkl:l≤k
    · have hmin:min R l≤min R k:=min_le_min_left _ hkl
      exact sub_nonneg.mpr (pow_le_pow_left₀ (le_min hR hl) hmin _)
    · have h':k<l:=lt_of_not_ge hkl
      have hRk:R≤k:=(ha.le.trans (hhi h'))
      rw [min_eq_left hRk,min_eq_left (hRk.trans h'.le),sub_self]

end
end MZ
