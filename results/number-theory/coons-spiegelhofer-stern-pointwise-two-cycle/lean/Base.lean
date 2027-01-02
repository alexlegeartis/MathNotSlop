import Mathlib.Data.Nat.BinaryRec
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
open Filter Set Topology
namespace CSS

/-- The two Stern updates, for a zero or one binary digit. -/
def step {R : Type*} [Add R] (b : Bool) (v : R × R) : R × R :=
  if b then (v.1+v.2,v.2) else (v.1,v.1+v.2)

/-- The Stern pair obtained by reading a natural number's binary digits. -/
def pair (n : ℕ) : ℕ × ℕ := Nat.binaryRec (motive := fun _ => ℕ × ℕ) (0,1)
  (fun b _ v => step b v) n

theorem pair_bit (b : Bool) (n : ℕ) : pair (Nat.bit b n) = step b (pair n) := by
  unfold pair
  exact Nat.binaryRec_eq b n (Or.inl rfl)

theorem pair_even (n : ℕ) : pair (2*n) = step false (pair n) := by
  simpa [Nat.bit_val] using pair_bit false n

theorem pair_odd (n : ℕ) : pair (2*n+1) = step true (pair n) := by
  simpa [Nat.bit_val,Nat.add_comm] using pair_bit true n

@[simp] theorem pair_zero : pair 0 = (0,1) := rfl
@[simp] theorem pair_one : pair 1 = (1,1) := rfl

def stern (n : ℕ) : ℕ := (pair n).1

@[simp] theorem stern_zero : stern 0 = 0 := rfl
@[simp] theorem stern_one : stern 1 = 1 := rfl

theorem pair_succ (n : ℕ) : (pair n).2 = stern (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let k := n/2
    have H : n = 2*k ∨ n = 2*k+1 := by dsimp [k]; omega
    rcases H with h|h
    · rw [h,pair_even,stern,pair_odd]
      simp [step,Nat.add_comm]
    · have hk : k<n := by omega
      have hnext : n+1 = 2*(k+1) := by omega
      rw [hnext,stern,pair_even,h,pair_odd]
      simpa [step,stern] using ih k hk

theorem stern_even (n : ℕ) : stern (2*n) = stern n := by
  simp [stern,pair_even,step]

theorem stern_odd (n : ℕ) : stern (2*n+1) = stern n + stern (n+1) := by
  rw [← pair_succ n]
  simp [stern,pair_odd,step]

theorem pair_coordinates (n : ℕ) : pair n = (stern n,stern (n+1)) :=
  Prod.ext rfl (pair_succ n)

theorem stern_pow_two (m : ℕ) : stern (2^m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ',stern_even,ih]

/-- Cast of the pair state to ℝ. -/
def rpair (n : ℕ) : ℝ × ℝ := ((pair n).1,(pair n).2)

theorem rpair_even (n : ℕ) : rpair (2*n) = step false (rpair n) := by
  simp [rpair,pair_even,step,Nat.cast_add]

theorem rpair_odd (n : ℕ) : rpair (2*n+1) = step true (rpair n) := by
  simp [rpair,pair_odd,step,Nat.cast_add]

theorem rpair_first (n : ℕ) : (rpair n).1 = stern n := rfl

@[simp] theorem rpair_one : rpair 1 = (1,1) := by simp [rpair]

theorem step_positive (b : Bool) (v : ℝ×ℝ) (h : 0 < v.1 ∧ 0 < v.2) :
    0 < (step b v).1 ∧ 0 < (step b v).2 := by
  cases b <;> simp [step] <;> constructor <;> linarith [h.1,h.2]

abbrev phi : ℝ := Real.goldenRatio

theorem phi_sq : phi^2 = phi+1 := Real.goldenRatio_sq

theorem phi_pos : 0<phi := Real.goldenRatio_pos

theorem phi_one : 1<phi := Real.one_lt_goldenRatio

theorem phi_large : 3/2 < phi := by
  have H := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h := Real.sqrt_nonneg (5:ℝ)
  have h2 : (2:ℝ) < Real.sqrt 5 := by nlinarith
  unfold phi Real.goldenRatio
  linarith

theorem phi_four : 6 < phi^4 := by
  have e : phi^4 = 3*phi+2 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,phi_sq]; nlinarith [phi_sq]
  rw [e]
  linarith [phi_large]

end CSS
