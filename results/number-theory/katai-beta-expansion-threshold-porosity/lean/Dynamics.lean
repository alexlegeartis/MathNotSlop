import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace Katai
noncomputable section

def L (q : ℝ) : ℝ := 1/(q-1)
def theta (q : ℝ) : ℝ := q⁻¹
def Admissible (q η : ℝ) : Prop := theta q≤η ∧ η≤theta q*L q

-- true is the regular tie rule (digit 1 at equality);
-- false is the quasi-regular tie rule (digit 0 at equality).
def digit (η : ℝ) (tie : Bool) (x : ℝ) : ℕ :=
  if x<η then 0 else if η<x then 1 else if tie then 1 else 0

def step (q η : ℝ) (tie : Bool) (x : ℝ) : ℝ := q*x-(digit η tie x : ℝ)

def residual (q η : ℝ) (tie : Bool) (x : ℝ) : ℕ→ℝ
  | 0 => x
  | n+1 => step q η tie (residual q η tie x n)

def expansion (q η : ℝ) (tie : Bool) (x : ℝ) (n : ℕ) : ℕ :=
  digit η tie (residual q η tie x n)

def agreement (q a b : ℝ) (ta tb : Bool) : Set ℝ :=
  {x∈Icc 0 (L q) | ∀ n : ℕ,expansion q a ta x n=expansion q b tb x n}

theorem L_pos {q : ℝ} (hq : 1<q) : 0<L q := by unfold L; positivity

theorem q_pos {q : ℝ} (hq : 1<q) : 0<q := by linarith

theorem qL {q : ℝ} (hq : 1<q) : q*L q-1=L q := by
  unfold L
  field_simp [show q-1≠0 by linarith]
  ring

theorem eta_product {q η : ℝ} (hq : 1<q) (hη : Admissible q η) :
    1≤q*η ∧ q*η≤L q := by
  have hp := q_pos hq
  have h1 := mul_le_mul_of_nonneg_left hη.1 hp.le
  have h2 := mul_le_mul_of_nonneg_left hη.2 hp.le
  unfold theta at h1 h2
  rw [mul_inv_cancel₀ hp.ne'] at h1
  rw [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at h2
  exact ⟨h1,h2⟩

theorem digit_binary (η : ℝ) (tie : Bool) (x : ℝ) : digit η tie x=0 ∨ digit η tie x=1 := by
  unfold digit
  split_ifs <;> simp_all

theorem digit_of_lt {η x : ℝ} (tie : Bool) (hx : x<η) : digit η tie x=0 := by
  simp [digit,hx]

theorem digit_of_gt {η x : ℝ} (tie : Bool) (hx : η<x) : digit η tie x=1 := by
  simp [digit,hx,not_lt_of_ge hx.le]

theorem digit_zero_le {η x : ℝ} {tie : Bool} (hd : digit η tie x=0) : x≤η := by
  by_contra! h
  rw [digit_of_gt tie h] at hd
  norm_num at hd

theorem digit_one_ge {η x : ℝ} {tie : Bool} (hd : digit η tie x=1) : η≤x := by
  by_contra! h
  rw [digit_of_lt tie h] at hd
  norm_num at hd

theorem step_in {q η x : ℝ} (hq : 1<q) (ha : Admissible q η) (tie : Bool)
    (hx : x∈Icc 0 (L q)) : step q η tie x∈Icc 0 (L q) := by
  have hp := q_pos hq
  have h := eta_product hq ha
  rcases digit_binary η tie x with hd|hd
  · have hle := digit_zero_le hd
    unfold step
    rw [hd,Nat.cast_zero,sub_zero]
    exact ⟨mul_nonneg hp.le hx.1,(mul_le_mul_of_nonneg_left hle hp.le).trans h.2⟩
  · have hge := digit_one_ge hd
    unfold step
    rw [hd,Nat.cast_one]
    exact ⟨by linarith [(mul_le_mul_of_nonneg_left hge hp.le).trans' h.1],
      by linarith [mul_le_mul_of_nonneg_left hx.2 hp.le,qL hq]⟩

theorem residual_in {q η x : ℝ} (hq : 1<q) (ha : Admissible q η) (tie : Bool)
    (hx : x∈Icc 0 (L q)) (n : ℕ) : residual q η tie x n∈Icc 0 (L q) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact step_in hq ha tie ih

theorem expansion_binary (q η : ℝ) (tie : Bool) (x : ℝ) (n : ℕ) :
    expansion q η tie x n=0 ∨ expansion q η tie x n=1 :=
  digit_binary _ _ _

theorem residual_agree {q a b x : ℝ} {ta tb : Bool} (hx : x∈agreement q a b ta tb)
    (n : ℕ) : residual q a ta x n=residual q b tb x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change q*residual q a ta x n-(expansion q a ta x n : ℝ)=q*residual q b tb x n-(expansion q b tb x n : ℝ)
    rw [ih,hx.2 n]

theorem common_zero {q a b x : ℝ} {ta tb : Bool} (hx : x∈agreement q a b ta tb)
    {n : ℕ} (h : expansion q a ta x n=0) : residual q a ta x n≤a :=
  digit_zero_le h

theorem common_one {q a b x : ℝ} {ta tb : Bool} (hx : x∈agreement q a b ta tb)
    {n : ℕ} (h : expansion q a ta x n=1) : b≤residual q a ta x n := by
  rw [residual_agree hx n]
  apply digit_one_ge (tie:=tb)
  change expansion q b tb x n=1
  rwa [←hx.2 n]

theorem agreement_avoids {q a b x : ℝ} {ta tb : Bool} (hx : x∈agreement q a b ta tb)
    (n : ℕ) : residual q a ta x n ∉ Ioo a b := by
  intro h
  rcases expansion_binary q a ta x n with he|he
  · exact not_le_of_gt h.1 (common_zero hx he)
  · exact not_le_of_gt h.2 (common_one hx he)

-- Difference of two trajectories with the same first n digits: no differentiability
-- or assumptions about other points of the initial interval.
theorem residual_diff {q η x y : ℝ} {tie : Bool} {n : ℕ}
    (h : ∀ j<n,expansion q η tie x j=expansion q η tie y j) :
    residual q η tie y n-residual q η tie x n=q^n*(y-x) := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    have he := ih (fun j hj=>h j (Nat.lt_succ_of_lt hj))
    change (q*residual q η tie y n-(expansion q η tie y n : ℝ))-
      (q*residual q η tie x n-(expansion q η tie x n : ℝ))=q^(n+1)*(y-x)
    rw [h n (Nat.lt_succ_self n),pow_succ]
    linarith [congrArg (fun z=>q*z) he]

-- Actual beta expansion: finite sums with the residual remainder.
theorem expansion_partial {q : ℝ} (hq : q≠0) (η : ℝ) (tie : Bool) (x : ℝ) (n : ℕ) :
    x=(∑ j ∈ Finset.range n,(expansion q η tie x j : ℝ)*q⁻¹^(j+1))+
      residual q η tie x n*q⁻¹^n := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : residual q η tie x (n+1)=q*residual q η tie x n-(expansion q η tie x n : ℝ) := rfl
    rw [he,pow_succ]
    calc
      x = (∑ j ∈ Finset.range n,(expansion q η tie x j : ℝ)*q⁻¹^(j+1))+
          residual q η tie x n*q⁻¹^n := ih
      _ = _ := by
        field_simp [hq]
        ring

theorem expansion_represents {q η x : ℝ} (hq : 1<q) (ha : Admissible q η) (tie : Bool)
    (hx : x∈Icc 0 (L q)) :
    HasSum (fun j : ℕ=>(expansion q η tie x j : ℝ)*q⁻¹^(j+1)) x := by
  have hp := q_pos hq
  apply (hasSum_iff_tendsto_nat_of_nonneg (show ∀ j : ℕ,0≤(expansion q η tie x j : ℝ)*q⁻¹^(j+1) from by intro j; positivity) x).mpr
  have hi : |q⁻¹|<1 := by rw [abs_of_pos (inv_pos.mpr hp)]; exact inv_lt_one_of_one_lt₀ hq
  have hzero := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hi
  have hprod : Tendsto (fun n=>residual q η tie x n*q⁻¹^n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>mul_nonneg (residual_in hq ha tie hx n).1 (pow_nonneg (inv_nonneg.mpr hp.le) _))
      (fun n=>mul_le_mul_of_nonneg_right (residual_in hq ha tie hx n).2 (pow_nonneg (inv_nonneg.mpr hp.le) _))
    simpa using hzero.const_mul (L q)
  have he (n : ℕ) : (∑ j ∈ Finset.range n,(expansion q η tie x j : ℝ)*q⁻¹^(j+1))=
      x-residual q η tie x n*q⁻¹^n := by linarith [expansion_partial hp.ne' η tie x n]
  simp_rw [he]
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x)).sub hprod

#print axioms residual_diff
#print axioms expansion_represents
end
end Katai
