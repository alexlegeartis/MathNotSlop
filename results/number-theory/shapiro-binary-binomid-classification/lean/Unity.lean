import Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace SB
open scoped Polynomial

/-- Rational algebraic integers are integral, applied to the trace of a
    root of unity. This is the classical short proof of the four possible
    coefficient cases; no number-field-degree or enumeration axiom. -/
theorem unity_trace_integer {z:ℂ} (_hz:z≠0) {n:ℕ} (hn:0<n) (H:z^n=1)
    {t:ℚ} (ht:z+z⁻¹=(t:ℂ)) :
    ∃ k:ℤ, z+z⁻¹=(k:ℂ) ∧ -2≤k ∧ k≤2 := by
  have Hinv:(z⁻¹)^n=1:=by rw [inv_pow,H,inv_one]
  have hi:IsIntegral ℤ z := IsIntegral.of_pow hn (H ▸ isIntegral_one)
  have hj:IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hn (Hinv ▸ isIntegral_one)
  have htrace:=hi.add hj
  rw [ht] at htrace
  have hrat:IsIntegral ℤ t:=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℂ)).mp htrace
  obtain ⟨k,hk⟩:=UniqueFactorizationMonoid.integer_of_integral hrat
  have hc:(k:ℂ)=(t:ℂ):=by exact_mod_cast hk
  have he:z+z⁻¹=(k:ℂ):=ht.trans hc.symm
  have hz1:‖z‖=1:=Complex.norm_eq_one_of_pow_eq_one H hn.ne'
  have hz2:‖z⁻¹‖=1:=Complex.norm_eq_one_of_pow_eq_one Hinv hn.ne'
  have hb:=norm_add_le z z⁻¹
  rw [he,hz1,hz2,Complex.norm_intCast] at hb
  have hh: |(k:ℝ)|≤2:=by linarith
  have hh':(-2:ℝ)≤k ∧ (k:ℝ)≤2:=(abs_le.mp hh)
  exact ⟨k,he,by exact_mod_cast hh'.1,by exact_mod_cast hh'.2⟩

/-- Root of unity ratio for distinct nonzero roots necessarily gives the
    four coefficient cases. The reverse directions and precise orders
    were checked in Roots.lean. -/
theorem unity_to_coeffs {P Q:ℤ} {a b:ℂ} (hS:a+b=(P:ℂ)) (hP:a*b=(Q:ℂ))
    (ha:a≠0) (hb:b≠0) (hab:a≠b)
    {n:ℕ} (hn:0<n) (H:(a/b)^n=1) : TorsionCoeffs P Q := by
  let z:=a/b
  have hz:z≠0:=div_ne_zero ha hb
  have hz1:z≠1:=by
    intro h
    apply hab
    dsimp [z] at h
    exact (div_eq_iff hb).mp h |>.trans (one_mul _)
  have hq:(Q:ℂ)≠0:=by rw [←hP]; exact mul_ne_zero ha hb
  let t:ℚ:=(P:ℚ)^2/(Q:ℚ)-2
  have Ht : z+z⁻¹=(t:ℂ) := by
    dsimp [z,t]
    push_cast
    rw [←hS,←hP]
    field_simp
    ring
  obtain ⟨k,hk,hlo,hhi⟩:=unity_trace_integer hz hn H Ht
  have hk':(k:ℂ)=(P:ℂ)^2/(Q:ℂ)-2:=by
    rw [←hk,Ht]
    dsimp [t]
    push_cast
    rfl
  have hh:(P:ℂ)^2=((k:ℂ)+2)*(Q:ℂ):=by
    apply (div_eq_iff hq).mp
    linear_combination -hk'
  have he:P^2=(k+2)*Q:=by exact_mod_cast hh
  interval_cases k
  · left
    norm_num at he
    exact he
  · right; left
    linarith
  · right; right; left
    simpa using he
  · right; right; right
    simpa using he
  · exfalso
    have H2:z+z⁻¹=(2:ℂ):=by simpa using hk
    have H3:(z-1)^2=0:=by
      field_simp at H2
      linear_combination H2
    exact hz1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero H3))

end SB
