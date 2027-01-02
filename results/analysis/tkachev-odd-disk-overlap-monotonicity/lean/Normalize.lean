import Result
open Finset
namespace Tk
lemma asc267_tail (x : ℝ) (r : ℕ) : asc x (r+1) = asc x r * (x+r) :=
  by unfold asc; rw [prod_range_succ]
lemma asc267_head (x : ℝ) (r : ℕ) : asc x (r+1) = x * asc (x+1) r := by
  induction r with
  | zero => simp [asc]
  | succ r ih =>
    rw [asc267_tail,ih,asc267_tail]
    push_cast
    ring
lemma asc267_two (r : ℕ) : asc 2 r = ((r:ℝ)+1)*r.factorial := by
  induction r with
  | zero => simp [asc]
  | succ r ih =>
    rw [asc267_tail,ih,Nat.factorial_succ]
    push_cast
    ring
set_option maxHeartbeats 800000 in
lemma coeff267 (k b r : ℕ) (hr : r ≤ k) :
    asc ((k:ℝ)+b+2) r * asc ((r:ℝ)+2) (k-r) * (-1:ℝ)^r =
    ((k:ℝ)+1)*coeffR k b r * r.factorial * (k-r).factorial := by
  induction r with
  | zero =>
    rw [coeffR_zero,Nat.sub_zero,Nat.cast_zero,zero_add,asc267_two]
    simp [asc]
  | succ r ih =>
    let m := k-(r+1)
    have ek : k-r=m+1 := by unfold m; omega
    have em : (k:ℝ)-r = (m:ℝ)+1 := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show k=m+1+r by unfold m; omega)
    have H := ih (by omega)
    rw [ek,asc267_head,Nat.factorial_succ] at H
    push_cast at H
    rw [asc267_tail,coeffR_succ,Nat.factorial_succ,pow_succ]
    change _ = _ * (m.factorial:ℝ)
    push_cast
    rw [em,show (r:ℝ)+1+2=r+2+1 by ring]
    have h1 : (r:ℝ)+1 ≠ 0 := by positivity
    have h2 : (r:ℝ)+2 ≠ 0 := by positivity
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (mul_ne_zero h1 h2)]
    linear_combination -((r:ℝ)+1)*((k:ℝ)+b+2+r)*H
theorem normalize267 (k b : ℕ) (y : ℝ) :
    jac k 1 b (1-2*y) = ((k:ℝ)+1)*F k b y := by
  rw [jac,F_eval,mul_sum]
  refine sum_congr rfl ?_
  intro r hr
  have h := coeff267 k b r (by simpa using hr)
  rw [show (k:ℝ)+1+b+1=k+b+2 by ring,show (1:ℝ)+r+1=r+2 by ring,
    show (1-2*y-1)/2=(-1)*y by ring,mul_pow]
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linear_combination y^r*h
end Tk

namespace Tk
/-- The remaining classical Jacobi results, without a normalization premise. -/
structure ClassicalJacobiInput : Prop where
  reflect : ∀ m α β x, jac m α β x = (-1:ℝ)^m*jac m β α (-x)
  deflate : ∀ (m b : ℕ) (x : ℝ), 1≤m →
    (m:ℝ)*jac m (-1) b x = ((m:ℝ)+b)*((x-1)/2)*jac (m-1) 1 b x
  zeros : ∀ (k b : ℕ) (y : ℝ), 1≤k → jac k 1 b (1-2*y)=0 → 0<y ∧ y<1
lemma JacobiInput.of_classical (J : ClassicalJacobiInput) : JacobiInput where
  reflect := J.reflect
  deflate := J.deflate
  normalize := normalize267
  zeros := J.zeros
/-- Odd critical disk overlap, using only the classical reflect/deflate/zero facts
and Tkachev's original radius theorem as prior inputs. -/
theorem odd_monotone_classical (J : ClassicalJacobiInput) (T : TkachevInput)
    (m : ℕ) (hm : 2≤m) : beta (2*m-1)<beta (2*m+1) :=
  odd_monotone (JacobiInput.of_classical J) T m hm
/-- Both original monotonicity questions, with the older even result explicitly cited. -/
theorem both_parities_classical (J : ClassicalJacobiInput) (T : TkachevInput)
    (E : EvenScaleInput) (m : ℕ) (hm : 2≤m) :
    beta (2*m-1)<beta (2*m+1) ∧ beta (2*m)<beta (2*m+2) :=
  both_parities (JacobiInput.of_classical J) T E m hm
end Tk
