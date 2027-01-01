import Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

open Set Filter Finset
open scoped OnePoint Topology BigOperators
namespace VN
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]

def weight (q : ℝ) (n : ℕ) : ℝ := q^n-q^(n+1)
lemma weight_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) : 0 ≤ weight q n := by
  rw [weight,pow_succ]
  nlinarith [mul_nonneg (pow_nonneg hq n) (sub_nonneg.mpr hq')]
lemma weight_le {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : weight q n ≤ q^n :=
  sub_le_self _ (pow_nonneg hq _)
lemma weight_sum (q : ℝ) (n : ℕ) : (∑ k ∈ range n, weight q k)+q^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,weight]
    linarith

/-- Finite-start action, in the difference-eigenfunction form. -/
def V (q : ℝ) (f : E 𝕜) : ℕ → 𝕜
  | 0 => f (↑(0:ℕ))
  | n+1 => V q f n + ((q^(n+1):ℝ):𝕜)*(f (↑(n+1)) - f (↑n))
@[simp] lemma V_zero (q : ℝ) (f : E 𝕜) : V q f 0 = f (↑(0:ℕ)) := rfl
lemma V_succ (q : ℝ) (f : E 𝕜) (n : ℕ) :
    V q f (n+1) = V q f n + ((q^(n+1):ℝ):𝕜)*(f (↑(n+1)) - f (↑n)) := rfl

lemma V_formula (q : ℝ) (f : E 𝕜) (n : ℕ) :
    V q f n = (∑ k ∈ range n, ((weight q k:ℝ):𝕜)*f (↑k)) + ((q^n:ℝ):𝕜)*f (↑n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [V_succ,ih,sum_range_succ,weight]
    push_cast
    ring

lemma V_one (f : E 𝕜) (n : ℕ) : V 1 f n = f (↑n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [V_succ,ih]; simp

lemma V_add (q : ℝ) (f g : E 𝕜) (n : ℕ) : V q (f+g) n = V q f n+V q g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [V_succ,ih,V_succ,V_succ]
    simp only [ContinuousMap.add_apply]
    ring
lemma V_smul (q : ℝ) (c : 𝕜) (f : E 𝕜) (n : ℕ) : V q (c • f) n = c*V q f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [V_succ,ih,V_succ]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    ring
lemma V_const (q : ℝ) (c : 𝕜) (n : ℕ) : V q (ContinuousMap.const K c) n = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [V_succ,ih]; simp

lemma V_norm {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (f : E 𝕜) (n : ℕ) :
    ‖V q f n‖ ≤ ‖f‖ := by
  rw [V_formula]
  have h₁ : ∑ k ∈ range n, ‖((weight q k:ℝ):𝕜)*f (↑k)‖ ≤
      ∑ k ∈ range n, weight q k * ‖f‖ := by
    apply sum_le_sum
    intro k hk
    rw [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (weight_nonneg hq hq' k)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight_nonneg hq hq' _)
  have h₂ : ‖((q^n:ℝ):𝕜)*f (↑n)‖ ≤ q^n*‖f‖ := by
    rw [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (pow_nonneg hq _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (pow_nonneg hq _)
  calc
    _ ≤ ‖∑ k ∈ range n, ((weight q k:ℝ):𝕜)*f (↑k)‖ + ‖((q^n:ℝ):𝕜)*f (↑n)‖ := norm_add_le _ _
    _ ≤ (∑ k ∈ range n, weight q k * ‖f‖) + q^n*‖f‖ :=
      add_le_add ((norm_sum_le _ _).trans h₁) h₂
    _ = ‖f‖ := by rw [← sum_mul,← add_mul,weight_sum,one_mul]

lemma V_pos {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {f : E ℝ}
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) : 0 ≤ V q f n := by
  rw [V_formula]
  exact add_nonneg (sum_nonneg fun k _ => mul_nonneg (weight_nonneg hq hq' k) (hf _))
    (mul_nonneg (pow_nonneg hq n) (hf _))

lemma V_mul {q r : ℝ} {f g : E 𝕜} (hg : ∀ n : ℕ, g (↑n) = V r f n) (n : ℕ) :
    V q g n = V (q*r) f n := by
  induction n with
  | zero => simpa only [V_zero] using hg 0
  | succ n ih =>
    rw [V_succ,ih,hg,hg,V_succ r f,V_succ (q*r) f,mul_pow]
    push_cast
    ring

/-- Limit value at the actual infinity point, with identity case separated. -/
def limitVal (q : ℝ) (f : E 𝕜) : 𝕜 :=
  if q = 1 then f ∞ else ∑' k : ℕ, ((weight q k:ℝ):𝕜)*f (↑k)

lemma V_tendsto {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (f : E 𝕜) :
    Tendsto (V q f) atTop (𝓝 (limitVal q f)) := by
  by_cases he : q=1
  · subst q
    have heq : V 1 f = fun n : ℕ => f (↑n) := funext (V_one f)
    rw [heq]
    simpa [limitVal] using tendsto_nat f
  have hlt : q < 1 := lt_of_le_of_ne hq' he
  rw [limitVal,if_neg he]
  have hs : Summable (fun k : ℕ => ((weight q k:ℝ):𝕜)*f (↑k)) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hlt).mul_right ‖f‖)
    intro k
    rw [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (weight_nonneg hq hq' k)]
    exact mul_le_mul (weight_le hq k) (f.norm_coe_le_norm _) (norm_nonneg _) (pow_nonneg hq _)
  have hr : Tendsto (fun n : ℕ => ((q^n:ℝ):𝕜)*f (↑n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun n : ℕ => q^n*‖f‖)
    · intro n
      simp only [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (pow_nonneg hq n)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (pow_nonneg hq _)
    · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).mul_const ‖f‖
  have H := hs.hasSum.tendsto_sum_nat.add hr
  simpa only [add_zero,← V_formula] using H

#print axioms V_tendsto
#print axioms V_norm
#print axioms V_mul
end
end VN
