import PrimeWindow

open scoped BigOperators
namespace BalancedPrimeMass

open scoped Classical in
theorem q_explicit_prime_window (s : Finset ℕ) {x z u : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hu : u ≤ x/(z+1)) (hu0 : 0 < u)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤z)
    {ε δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
    let U := tiltedProduct s (-1)
    let V := tiltedProduct s (-1+δ)
    let a := (1+ε)*x/Real.log z
    let b := (1-ε)*((x:ℝ)-u)/Real.log x
    b*(U-(u:ℝ)^(-δ)*V)-(Nat.primeCounting z:ℝ)*u ≤ Q ∧
    Q ≤ (x:ℝ)^(1-δ)*V+a*U := by
  classical
  dsimp only
  have hx0 : 0 < x := by omega
  have hux : u ≤ x := hu.trans (Nat.div_le_self ..)
  have ha : 0 ≤ (1+ε)*(x:ℝ)/Real.log z :=
    div_nonneg (by positivity) (Real.log_pos (by exact_mod_cast hz)).le
  have hb : 0 ≤ (1-ε)*((x:ℝ)-u)/Real.log x :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr (by exact_mod_cast hux)))
      (Real.log_pos (by exact_mod_cast hz.trans_le hzx)).le
  have hc : 0 ≤ (Nat.primeCounting z:ℝ) := by positivity
  obtain ⟨up,lo⟩ := prime_window_bounds hz hu hzx he he' pnt
  obtain ⟨l,h⟩ := q_sandwich s hxs hs hu ha hb hc up lo
  have htail := smooth_harmonic_tail s (fun p hp => (hs p hp).1) hd hd' hu0
  simp only [Real.rpow_neg_one] at htail
  have hrank := rankin_count s (fun p hp => (hs p hp).1) (sub_pos.mpr hd') hx0
  rw [show -(1-δ) = -1+δ by ring] at hrank
  exact ⟨(sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith only [htail]) hb) _).trans l,
    h.trans (add_le_add_left hrank _)⟩

#print axioms q_explicit_prime_window
end BalancedPrimeMass

namespace BalancedPrimeMass
open scoped BigOperators
open scoped Classical in
theorem r_explicit_prime_window (s : Finset ℕ) {x z : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) (k : ℕ)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
    let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
      2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
    |R - x * ∏ p∈s, (1-(p:ℝ)⁻¹)| ≤ E + ((1+ε)*x/Real.log z) *
      ∏ p∈((Finset.Icc 1 (x/(z+1))).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹ := by
  classical
  dsimp only
  let A := (((Finset.Icc 1 x).filter (Avoid s)).card : ℝ)
  let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
  let W := (∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Avoid s), (primeRangeCount z (x/m) : ℝ))
  let M := (x:ℝ) * ∏ p∈s, (1-(p:ℝ)⁻¹)
  let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
      2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
  have heq : R+W=A := by
    dsimp [R,W,A]
    exact_mod_cast count_r_cofactor s hxs hs
  have havoid : |A-M| ≤ E := by
    have h := Rat.cast_le (K := ℝ).2 (uniform_avoidance_error s (fun p hp => (hs p hp).1) x k)
    have hf : (Finset.Icc 1 x).filter (Avoid s) = (Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬p ∣ n) := by
      ext n
      simp [Avoid, Finset.mem_filter]
    dsimp only [A]
    rw [hf]
    simpa [M,E,euler,Rat.cast_abs,Rat.cast_sum,Rat.cast_prod,one_div] using h
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ha : 0 ≤ (1+ε)*(x:ℝ)/Real.log z :=
    div_nonneg (by positivity) (Real.log_pos (by exact_mod_cast hz)).le
  have hup := (prime_window_bounds (u := 0) hz (Nat.zero_le _) hzx he he' pnt).1
  have hrem := r_large_removal s x z (fun p hp => (hs p hp).1) ha hup
  change |R-M| ≤ E+_
  rw [show R-M = (A-M)+(-W) by linarith only [heq]]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg hW]
  exact add_le_add havoid hrem

#print axioms r_explicit_prime_window
end BalancedPrimeMass
