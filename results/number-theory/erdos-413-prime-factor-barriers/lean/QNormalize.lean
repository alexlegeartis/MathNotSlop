import Normalize
open scoped BigOperators
namespace BalancedPrimeMass
open scoped Classical in
theorem q_normalized (s : Finset ℕ) {x z u : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hu : u ≤ x/(z+1)) (hu0 : 0 < u)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤z)
    {ε δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
    let U := tiltedProduct s (-1)
    let V := tiltedProduct s (-1+δ)
    let A := (1+ε)*(Real.log x/Real.log z)
    let B := (1-ε)*(1-(u:ℝ)/x)
    B*(1-(u:ℝ)^(-δ)*(V/U)) - (Nat.primeCounting z:ℝ)*u*Real.log x/(x*U) ≤
      Q*Real.log x/(x*U) ∧
    Q*Real.log x/(x*U) ≤ A + Real.log x*((x:ℝ)^(-δ))*(V/U) := by
  classical
  dsimp only
  let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
  let U := tiltedProduct s (-1)
  let V := tiltedProduct s (-1+δ)
  let a := (1+ε)*(x:ℝ)/Real.log z
  let b := (1-ε)*((x:ℝ)-u)/Real.log x
  let B := (1-ε)*(1-(u:ℝ)/x)
  have hx : (0:ℝ) < x := by exact_mod_cast (show 0<x by omega)
  have hU : 0 < U := product_pos_of_primes s (fun p hp => (hs p hp).1)
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hz.trans_le hzx)
  have hz' : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hm : 0 ≤ Real.log (x:ℝ)/((x:ℝ)*U) := by positivity
  have hpow : (x:ℝ)^(1-δ) = x*(x:ℝ)^(-δ) := by
    rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]
  obtain ⟨lo,up⟩ := q_explicit_prime_window s hz hzx hxs hu hu0 hs he he' hd hd' pnt
  have lo' := mul_le_mul_of_nonneg_right lo hm
  have up' := mul_le_mul_of_nonneg_right up hm
  have hQ : Q*Real.log (x:ℝ)/((x:ℝ)*U) = Q*(Real.log (x:ℝ)/((x:ℝ)*U)) := by ring
  rw [← hQ] at lo' up'
  constructor
  · refine le_trans (le_of_eq ?_) lo'
    change B*(1-(u:ℝ)^(-δ)*(V/U)) - _ =
      (b*(U-(u:ℝ)^(-δ)*V)-(Nat.primeCounting z:ℝ)*u) * _
    dsimp only [B,b,U,V]
    field_simp [hx.ne',hl.ne',hz'.ne',(show tiltedProduct s (-1) ≠ 0 from hU.ne')]
    <;> ring
  · refine le_trans up' (le_of_eq ?_)
    change ((x:ℝ)^(1-δ)*V+a*U)*_ = _
    rw [hpow]
    dsimp only [a,U,V]
    field_simp [hx.ne',hl.ne',hz'.ne',(show tiltedProduct s (-1) ≠ 0 from hU.ne')]
    <;> ring

#print axioms q_normalized
end BalancedPrimeMass
