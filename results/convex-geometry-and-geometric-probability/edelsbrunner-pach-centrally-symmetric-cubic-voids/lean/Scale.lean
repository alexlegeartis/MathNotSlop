import Body
import Mathlib.Analysis.SpecificLimits.Basic
namespace Void
noncomputable section
structure Scale (m : ℕ) where
  n : ℕ
  big : m ≤ n
  small : r n * (m:ℝ) ≤ 1/100
  pos : 1 ≤ (m : ℝ)
namespace Scale
variable {m : ℕ} (a : Scale m)
def choose (m : ℕ) (hm : 1 ≤ m) : Scale m := by
  have h : Filter.Tendsto r Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he := ((h.mul_const (m:ℝ)).eventually (gt_mem_nhds (show (0:ℝ)*m < 1/100 by norm_num))).and
    (Filter.eventually_ge_atTop m)
  exact ⟨he.exists.choose,he.exists.choose_spec.2,he.exists.choose_spec.1.le, by exact_mod_cast hm⟩
def R := r a.n
def δ := a.R^8/100
def step := a.R^3*a.δ/20
def D := a.R^2*a.δ/100
def u (i : Fin m) := (i.val:ℝ)*a.δ
def z (i : Fin m) := -(i.val:ℝ)*a.step
def idx (k : Fin m) := a.n + k.val
def s (k : Fin m) := r (a.idx k)
lemma R0 : 0 < a.R := rp _
lemma R1 : a.R ≤ 1 := ru _
lemma small' : a.R * (m:ℝ) ≤ 1/100 := a.small
lemma δ0 : 0 < a.δ := by have := a.R0; unfold δ; positivity
lemma D0 : 0 < a.D := by have := a.R0; have := a.δ0; unfold D; positivity
lemma st : 0 < a.step := by have := a.R0; have := a.δ0; unfold step; positivity
lemma sl (k : Fin m) : a.R^2 ≤ a.s k := by
  unfold R s idx r
  rw [← pow_mul]
  have := a.big
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega
lemma su (k : Fin m) : a.s k ≤ a.R :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
lemma sp (k : Fin m) : 0 < a.s k := rp _
lemma sb (k : Fin m) : a.s k ≤ 1 := ru _
lemma Dbound (k : Fin m) : a.D ≤ a.s k ^ 5 /128 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (a.sl k) 5
  unfold D δ
  linarith [show 0 ≤ a.R^10 by positivity]
lemma Dl : a.D ≤ 1 := by
  have h := pow_le_one₀ a.R0.le a.R1 (n:=10)
  unfold D δ; linarith
lemma ub (i k : Fin m) : 0 ≤ a.u i ∧ a.u i ≤ a.s k/16 := by
  have q : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
  have h := (mul_le_mul_of_nonneg_left q a.R0.le).trans a.small'
  have e := pow_le_pow_of_le_one a.R0.le a.R1 (show 2 ≤ 7 by decide)
  have f := mul_le_mul_of_nonneg_right h (pow_nonneg a.R0.le 7)
  have g := a.δ0
  unfold u
  exact ⟨by positivity,by unfold δ; linarith [a.sl k, sq_nonneg a.R]⟩
lemma zb (i : Fin m) : -a.D ≤ a.z i ∧ a.z i ≤ 0 := by
  have q : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
  have h := (mul_le_mul_of_nonneg_left q a.R0.le).trans a.small'
  have f := mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg a.R) a.δ0.le)
  unfold z
  constructor
  · unfold step D; linarith [mul_nonneg (sq_nonneg a.R) a.δ0.le]
  · exact mul_nonpos_of_nonpos_of_nonneg (by simp) a.st.le
lemma thin (k : Fin m) {v : ℝ} (hv : v ≤ (m:ℝ)*a.δ) :
    a.s k^4*v/8 < a.step := by
  have e := mul_le_mul_of_nonneg_left hv (pow_nonneg (a.sp k).le 4)
  have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (a.sp k).le (a.su k) 4)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) a.δ0.le)
  have g := mul_le_mul_of_nonneg_right a.small' (mul_nonneg (pow_nonneg a.R0.le 3) a.δ0.le)
  have h := a.st
  unfold step at *
  linarith
lemma uSep {i j : Fin m} (h : i < j) : a.u i + a.δ ≤ a.u j := by
  have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold u; linarith [mul_le_mul_of_nonneg_right e a.δ0.le]
lemma zSep {i j : Fin m} (h : i < j) : a.z j + a.step ≤ a.z i := by
  have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold z; linarith [mul_le_mul_of_nonneg_right e a.st.le]
