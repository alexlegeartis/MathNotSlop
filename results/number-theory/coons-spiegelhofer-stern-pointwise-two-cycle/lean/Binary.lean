import Base
import Mathlib.Algebra.Order.Floor.Semiring
noncomputable section
open Filter Set Topology
namespace CSS

/-- Natural floor of the dyadic dilation; only nonnegative x is used. -/
def k (x : ℝ) (m : ℕ) : ℕ := ⌊(2:ℝ)^m*x⌋₊

def rem (x : ℝ) (m : ℕ) : ℝ := (2:ℝ)^m*x - k x m

def digit (x : ℝ) (m : ℕ) : Bool := decide (1 ≤ 2*rem x m)

theorem rem_bounds {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 ≤ rem x m ∧ rem x m < 1 := by
  have H := Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) m) hx)
  have G := Nat.lt_floor_add_one ((2:ℝ)^m*x)
  unfold rem k
  constructor <;> linarith

theorem k_zero {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : k x 0 = 0 := by
  unfold k
  simp only [pow_zero,one_mul]
  exact (Nat.floor_eq_iff hx).mpr (by simpa using And.intro hx h1)

theorem k_step {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    k x (m+1) = 2*k x m + if digit x m then 1 else 0 := by
  have hr := rem_bounds hx m
  have h := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (m+1)) hx
  by_cases H : 1 ≤ 2*rem x m
  · have hd : digit x m = true := by simp [digit,H]
    simp only [hd,if_pos rfl]
    change ⌊(2:ℝ)^(m+1)*x⌋₊ = 2*k x m+1
    apply (Nat.floor_eq_iff h).mpr
    push_cast
    rw [pow_succ]
    unfold rem at H hr
    constructor <;> linarith [hr.1,hr.2]
  · have hd : digit x m = false := by simp [digit,H]
    simp only [hd,Bool.false_eq_true,if_false,Nat.add_zero]
    change ⌊(2:ℝ)^(m+1)*x⌋₊ = 2*k x m
    apply (Nat.floor_eq_iff h).mpr
    push_cast
    rw [pow_succ]
    unfold rem at H hr
    constructor <;> linarith [hr.1,hr.2]

theorem rem_step {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    rem x (m+1) = 2*rem x m - (if digit x m then 1 else 0) := by
  unfold rem
  rw [k_step hx,pow_succ]
  cases h : digit x m <;> simp only [h,Bool.false_eq_true,if_false,if_true,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> ring

theorem k_one (m : ℕ) : k 1 m = 2^m := by
  unfold k
  rw [mul_one]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Nat.floor_natCast (R:=ℝ) ((2:ℕ)^m)

def idx (x : ℝ) (m : ℕ) : ℕ := 2^m+k x m

theorem idx_zero {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : idx x 0 = 1 := by
  simp [idx,k_zero hx h1]

theorem idx_step {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    idx x (m+1) = 2*idx x m + if digit x m then 1 else 0 := by
  simp only [idx,pow_succ',k_step hx]
  omega

theorem idx_one (m : ℕ) : idx 1 m = 2^(m+1) := by
  rw [idx,k_one,pow_succ]
  omega

/-- The non-dyadic rationals of denominator 3 times a power of two. -/
def Exceptional (x : ℝ) : Prop :=
  ∃ (t a : ℕ), a%3 ≠ 0 ∧ x = (a:ℝ)/(3*(2:ℝ)^t)

def Dyadic (x : ℝ) : Prop := ∃ (t a : ℕ), x = (a:ℝ)/(2:ℝ)^t

theorem dyadic_rem {x : ℝ} {a t : ℕ} (h : x = (a:ℝ)/(2:ℝ)^t) :
    rem x t = 0 := by
  have he : (2:ℝ)^t*x = a := by
    rw [h]
    field_simp
  have hk : k x t = a := by unfold k; rw [he,Nat.floor_natCast]
  rw [rem,he,hk,sub_self]

theorem rem_zero_step {x : ℝ} (hx : 0 ≤ x) {t : ℕ} (h : rem x t = 0) :
    rem x (t+1) = 0 ∧ digit x t = false := by
  have hd : digit x t = false := by simp [digit,h]
  rw [rem_step hx]
  simp [hd,h]

end CSS
