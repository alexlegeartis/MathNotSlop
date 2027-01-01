import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FromHH
open Finset

noncomputable def q (k : ℕ) : ℝ := (2*(k:ℝ)+1)/(2*(k:ℝ)+2)
noncomputable def beta (k : ℕ) : ℝ := 1-q k
noncomputable def r (k : ℕ) : ℝ := (2*(k:ℝ)+1)/(8*((k:ℝ)+1)^2*(2*(k:ℝ)+3))
noncomputable def a : ℕ→ℝ
  | 0 => 1
  | k+1 => a k * q k
noncomputable def b (k : ℕ) : ℝ := 1-a k
noncomputable def d : ℕ→ℝ
  | 0 => 1
  | k+1 => d k * r k
noncomputable def mu (k : ℕ) : ℝ := 1/(2*(k:ℝ))
noncomputable def mid (k : ℕ) : ℝ := b k+a k/2

@[simp] theorem a_zero : a 0=1 := rfl
@[simp] theorem d_zero : d 0=1 := rfl
@[simp] theorem a_succ (k : ℕ) : a (k+1)=a k*q k := rfl
@[simp] theorem d_succ (k : ℕ) : d (k+1)=d k*r k := rfl

theorem q_pos (k : ℕ) : 0<q k := by unfold q; positivity
theorem q_le (k : ℕ) : q k≤1 := by
  unfold q
  apply (div_le_iff₀ (by positivity)).2
  linarith

theorem beta_eq (k : ℕ) : beta k=1/(2*(k:ℝ)+2) := by
  unfold beta q
  field_simp
  ring

theorem beta_pos (k : ℕ) : 0<beta k := by rw [beta_eq]; positivity

theorem beta_le_quarter {k : ℕ} (hk : 1≤k) : beta k≤1/4 := by
  rw [beta_eq]
  apply (div_le_iff₀ (by positivity)).2
  have h : (1:ℝ)≤k := by exact_mod_cast hk
  linarith

theorem r_pos (k : ℕ) : 0<r k := by unfold r; positivity

theorem a_pos (k : ℕ) : 0<a k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [a_succ]; exact mul_pos ih (q_pos k)

theorem d_pos (k : ℕ) : 0<d k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [d_succ]; exact mul_pos ih (r_pos k)

theorem a_step_le (k : ℕ) : a (k+1)≤a k := by
  rw [a_succ]
  nlinarith [mul_nonneg (a_pos k).le (sub_nonneg.mpr (q_le k))]

theorem a_antitone : Antitone a := antitone_nat_of_succ_le a_step_le

theorem a_le_one (k : ℕ) : a k≤1 := by simpa using a_antitone (Nat.zero_le k)

theorem a_one : a 1=1/2 := by norm_num [a,q]
theorem a_two : a 2=3/8 := by norm_num [a,q]
theorem d_one : d 1=1/24 := by norm_num [d,r]

theorem a_succ_le_eighth {k : ℕ} (hk : 1≤k) : a (k+1)≤3/8 := by
  rw [←a_two]
  exact a_antitone (by omega)

theorem a_lower (k : ℕ) : 1/((k:ℝ)+1)≤a k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [a_succ]
    calc
      1/(((k+1:ℕ):ℝ)+1) ≤ (1/((k:ℝ)+1))*q k := by
        push_cast
        unfold q
        field_simp
        nlinarith [sq_nonneg (k:ℝ)]
      _ ≤ a k*q k := mul_le_mul_of_nonneg_right ih (q_pos k).le

theorem b_mem (k : ℕ) : b k∈Set.Icc (0:ℝ) 1 := by
  unfold b; exact ⟨sub_nonneg.mpr (a_le_one k), sub_le_self _ (a_pos k).le⟩

theorem mu_mem (k : ℕ) : mu (k+1)∈Set.Icc (0:ℝ) 1 := by
  unfold mu
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem b_shift (k : ℕ) : b (k+1)=b k+a k*beta k := by
  simp [b,beta,a_succ]; ring

theorem mid_gap (k : ℕ) : mid k-b (k+1)=a k*(1/2-beta k) := by
  rw [b_shift]; unfold mid; ring

theorem gap_six {k : ℕ} (hk : 1≤k) : 6*r k≤mid k-b (k+1) := by
  rw [mid_gap,beta_eq]
  unfold r
  have hK : 1≤(k:ℝ) := by exact_mod_cast hk
  have hA := a_lower k
  have hp : 0≤(1/2:ℝ)-1/(2*(k:ℝ)+2) := by
    have hb := beta_le_quarter hk
    rw [beta_eq] at hb
    linarith
  calc
    _ ≤ (1/((k:ℝ)+1))*(1/2-1/(2*(k:ℝ)+2)) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0≤(k:ℝ) by positivity),sq_nonneg ((k:ℝ)-1)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hp

/-- The source's coefficient product after incorporating 2^{-k}. -/
theorem d_product (k : ℕ) : d k=∏ j∈range k,r j := by
  induction k with
  | zero => simp
  | succ k ih => rw [d_succ, ih, Finset.prod_range_succ]

end FromHH
