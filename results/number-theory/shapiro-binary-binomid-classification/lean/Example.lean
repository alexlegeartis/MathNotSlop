import Recurrence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SB
open Finset
open scoped BigOperators

/-- The actual genuine order-two sequence used in the example. -/
def counterExt : Seq
  | 0 => -7
  | 1 => 2
  | n+2 => 2*counterExt (n+1)-4*counterExt n

def counter : Seq := pos counterExt

theorem counter_ext_rec : Rec 2 4 counterExt := fun _=>rfl
theorem counter_rec : Rec 2 4 counter := rec_pos counter_ext_rec
theorem counter_case : TorsionCase 2 4 3 (-8) := by
  unfold TorsionCase
  norm_num
theorem counter_drift : Drift counter 3 (-8) := torsion_drift counter_rec counter_case

theorem counter_nonzero : Nonzero counter := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n<3
    · interval_cases n <;> norm_num [counter,pos,counterExt]
    · have hlt:n-3<n:=by omega
      have hh:n=n-3+3:=by omega
      rw [hh,counter_drift]
      exact mul_ne_zero (by norm_num) (ih _ hlt)

theorem counter_finite : FiniteRect counter 3 := by
  intro c s h hc hc' hs hh hh'
  interval_cases c <;> interval_cases s <;> interval_cases h <;>
    norm_num [rectangle,block,Finset.prod_range_succ,counter,pos,counterExt]

/-- Negative terms are allowed; genuine order-two counterexample at every
    level, not just at level one. -/
theorem counter_alllevel : AllLevel counter :=
  (alllevel_finite_iff (by decide) counter_nonzero counter_drift).mpr counter_finite

theorem counter_not_divisible : ¬Divisible counter := by
  intro h
  have H := h 1 3 (by decide)
  norm_num [counter,pos,counterExt] at H

def RationalGeometric (f:Seq) : Prop :=
  ∃ C:ℚ,∀ n:ℕ,(f (n+1):ℚ)=C*(f n:ℚ)
theorem counter_genuine_two : ¬RationalGeometric counter := by
  rintro ⟨C,h⟩
  have H0:=h 0
  have H1:=h 1
  norm_num [counter,pos,counterExt] at H0 H1
  linarith

/-- The companion positive example is the absolute-value sequence of the
    same recurrence. Its order is exactly three even over the rationals. -/
def positiveCounter : Seq := fun n=>|counter n|
theorem positive_counter_positive : ∀ n,0<positiveCounter n :=
  fun n=>abs_pos.mpr (counter_nonzero n)
theorem positive_counter_nonzero : Nonzero positiveCounter :=
  fun n=>(positive_counter_positive n).ne'
theorem positive_counter_drift : Drift positiveCounter 3 8 := by
  intro n
  unfold positiveCounter
  rw [counter_drift]
  by_cases hn:0≤counter n
  · rw [abs_of_nonneg hn,abs_of_nonpos (by omega)]
    ring
  · rw [abs_of_neg (by omega : counter n<0),abs_of_nonneg (by omega)]
    ring
theorem positive_counter_finite : FiniteRect positiveCounter 3 := by
  intro c s h hc hc' hs hh hh'
  interval_cases c <;> interval_cases s <;> interval_cases h <;>
    norm_num [rectangle,block,Finset.prod_range_succ,positiveCounter,counter,pos,counterExt]
theorem positive_counter_alllevel : AllLevel positiveCounter :=
  (alllevel_finite_iff (by decide) positive_counter_nonzero positive_counter_drift).mpr positive_counter_finite
theorem positive_counter_not_divisible : ¬Divisible positiveCounter := by
  intro h
  have H:=h 1 3 (by decide)
  norm_num [positiveCounter,counter,pos,counterExt] at H

def RationalRec (P Q:ℚ) (f:Seq) : Prop :=
  ∀ n:ℕ,(f (n+2):ℚ)=P*(f (n+1):ℚ)-Q*(f n:ℚ)
theorem positive_counter_not_order_two : ∀ P Q:ℚ,¬RationalRec P Q positiveCounter := by
  intro P Q R
  have H0:=R 0
  have H1:=R 1
  have H2:=R 2
  norm_num [positiveCounter,counter,pos,counterExt] at H0 H1 H2
  linarith
theorem positive_counter_not_order_one : ¬RationalGeometric positiveCounter := by
  rintro ⟨C,h⟩
  apply positive_counter_not_order_two C 0
  intro n
  simpa using h (n+1)

/-- This satisfies the literal printed n≥1 recurrence with P=1,Q=0 but
    is not binomid. It diagnoses the old unconditional Q=0 statement. -/
def literalBad : Seq := fun n=>if n=0 then 2 else 3
theorem literal_bad_rec : Rec 1 0 literalBad := by intro n; simp [literalBad]
theorem literal_bad_nonzero : Nonzero literalBad := by intro n; unfold literalBad; split <;> norm_num
theorem literal_bad_not_binomid : ¬Binomid literalBad := by
  intro h
  have H:=h 1 1
  norm_num [literalBad] at H


-- IV-0128 supplied the short extension-obstruction argument.
theorem literal_bad_no_extension : ¬∃ F:Seq,Rec 1 0 F ∧ pos F=literalBad := by
  rintro ⟨F,R,E⟩
  have H : pos F 1=pos F 0 := by simpa [pos] using R 0
  rw [E] at H
  norm_num [literalBad] at H

end SB
