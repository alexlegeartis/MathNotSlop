import FurediReplay
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace OSP.Furedi

theorem cdiv_upper (a b : ℤ) (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h := Int.ediv_mul_add_emod (-a) b
  have hn := Int.emod_nonneg (-a) (ne_of_gt hb)
  rw [Int.neg_mul]
  omega

theorem cdiv_real (a b : ℤ) (hb : 0 < b) : (a : ℝ)/(b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  apply (div_le_iff₀ hb').2
  exact_mod_cast cdiv_upper a b hb

theorem fsqrt_sq_bounds (a : ℤ) (ha : 0 ≤ a) :
    0 ≤ fsqrt a ∧ fsqrt a * fsqrt a ≤ a ∧ a < (fsqrt a + 1)*(fsqrt a + 1) := by
  unfold fsqrt
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have hfloor := Nat.sqrt_le a.toNat
  have hceil := Nat.lt_succ_sqrt a.toNat
  have h : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have hfloorI : (Nat.sqrt a.toNat : ℤ)*(Nat.sqrt a.toNat : ℤ) ≤ (a.toNat : ℤ) := by
    exact_mod_cast hfloor
  have hceilI : (a.toNat : ℤ) < ((Nat.sqrt a.toNat : ℤ)+1)*((Nat.sqrt a.toNat : ℤ)+1) := by
    exact_mod_cast hceil
  rw [← h]
  exact ⟨hfloorI,hceilI⟩

theorem rounded_sqrt (a : ℤ) (ha : 0 ≤ a) :
    (fsqrt a : ℝ) ≤ Real.sqrt (a : ℝ) ∧ Real.sqrt (a : ℝ) ≤ (csqrt a : ℝ) := by
  obtain ⟨h0,h1,h2⟩ := fsqrt_sq_bounds a ha
  have sa : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have h0r : 0 ≤ (fsqrt a : ℝ) := by exact_mod_cast h0
  have h1r : (fsqrt a : ℝ)*(fsqrt a : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have h2r : (a : ℝ) < ((fsqrt a : ℝ)+1)*((fsqrt a : ℝ)+1) := by exact_mod_cast h2
  have hs := Real.sqrt_nonneg (a : ℝ)
  have he := Real.sq_sqrt sa
  constructor
  · nlinarith
  · unfold csqrt
    dsimp
    split
    · rename_i h
      have hr : (fsqrt a : ℝ) * (fsqrt a : ℝ) = (a : ℝ) := by exact_mod_cast h
      nlinarith
    · push_cast
      nlinarith

#print axioms rounded_sqrt
#print axioms cdiv_real

end OSP.Furedi
