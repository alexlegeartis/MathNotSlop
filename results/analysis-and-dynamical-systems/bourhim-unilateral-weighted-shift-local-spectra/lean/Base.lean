import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set Filter Finset
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

abbrev H := lp (fun _ : ℕ => ℂ) (2:ℝ≥0∞)
instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
lemma two_pos : 0 < (2:ℝ≥0∞).toReal := by norm_num
lemma mem2 {f : ℕ→ℂ} :
    Memℓp f (2:ℝ≥0∞) ↔ Summable (fun n=>‖f n‖^2) := by
  rw [memℓp_gen_iff two_pos]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
lemma sum2 (x : H) : Summable (fun n=>‖x n‖^2) := mem2.mp (lp.memℓp x)
lemma norm2 (x : H) : ‖x‖^2=∑' n,‖x n‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum two_pos x
lemma coord_le (x : H) (n : ℕ) : ‖x n‖≤‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x n
def e (n : ℕ) : H := lp.single 2 n 1
lemma e_self (n : ℕ) : e n n=1 := lp.single_apply_self _ _ _
lemma e_ne {n k : ℕ} (h : k≠n) : e n k=0 := lp.single_apply_ne _ _ _ h
lemma e_norm (n : ℕ) : ‖e n‖=1 := by rw [e,lp.norm_single (by norm_num),norm_one]
def ev (n : ℕ) : H →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ=>ℂ) 2 n

/-- Bounded strictly positive unilateral shift weights. -/
structure Weights where
  w : ℕ → ℝ
  pos : ∀ n, 0<w n
  M : ℝ
  bound : ∀ n, w n≤M

namespace Weights
variable (W : Weights)
lemma M_pos : 0<W.M := (W.pos 0).trans_le (W.bound 0)
def beta (n : ℕ) : ℝ := ∏ k∈range n,W.w k
@[simp] lemma beta_zero : W.beta 0=1 := rfl
lemma beta_pos (n : ℕ) : 0<W.beta n := Finset.prod_pos fun k _=>W.pos k
lemma beta_succ (n : ℕ) : W.beta (n+1)=W.beta n*W.w n := by simp [beta,Finset.prod_range_succ]
lemma beta_le (n : ℕ) : W.beta n≤W.M^n := by
  unfold beta
  calc
    _ ≤ ∏ _k∈range n,W.M := Finset.prod_le_prod (fun k _=>(W.pos k).le) (fun k _=>W.bound k)
    _ = W.M^n := by simp

def raw (x : H) : ℕ→ℂ
  | 0 => 0
  | n+1 => (W.w n:ℂ)*x n
lemma raw_le (x : H) (n : ℕ) : ‖W.raw x (n+1)‖^2≤W.M^2*‖x n‖^2 := by
  rw [raw,norm_mul,Complex.norm_real,Real.norm_of_nonneg (W.pos n).le,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W.pos n).le (W.bound n) 2) (sq_nonneg _)
lemma raw_mem (x : H) : Memℓp (W.raw x) (2:ℝ≥0∞) := by
  apply mem2.mpr
  rw [← summable_nat_add_iff 1]
  apply Summable.of_nonneg_of_le (fun n=>sq_nonneg _) (W.raw_le x)
  exact (sum2 x).mul_left _
def shiftVec (x : H) : H := ⟨W.raw x,W.raw_mem x⟩
@[simp] lemma shiftVec_zero (x : H) : W.shiftVec x 0=0 := rfl
@[simp] lemma shiftVec_succ (x : H) (n : ℕ) : W.shiftVec x (n+1)=(W.w n:ℂ)*x n := rfl
lemma shiftVec_bound (x : H) : ‖W.shiftVec x‖≤W.M*‖x‖ := by
  have H := norm2 (W.shiftVec x)
  have he := (sum2 (W.shiftVec x)).tsum_eq_zero_add
  rw [shiftVec_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add] at he
  rw [he] at H
  have hb : (∑' n,‖W.shiftVec x (n+1)‖^2) ≤ ∑' n,W.M^2*‖x n‖^2 :=
    (Summable.of_nonneg_of_le (fun n=>sq_nonneg _) (W.raw_le x) ((sum2 x).mul_left _)).tsum_le_tsum
      (W.raw_le x) ((sum2 x).mul_left _)
  rw [tsum_mul_left,← norm2 x] at hb
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg W.M_pos.le (norm_nonneg x))).mp
  rw [H,mul_pow]
  exact hb
def shiftLin : H →ₗ[ℂ] H where
  toFun := W.shiftVec
  map_add' x y := by
    apply lp.ext
    funext n
    cases n with
    | zero => simp [lp.coeFn_add]
    | succ n => simp [lp.coeFn_add,mul_add]
  map_smul' c x := by
    apply lp.ext
    funext n
    cases n with
    | zero => simp [lp.coeFn_smul]
    | succ n => simp [lp.coeFn_smul,smul_eq_mul,mul_left_comm]
def S : H →L[ℂ] H := W.shiftLin.mkContinuous W.M W.shiftVec_bound
@[simp] lemma S_zero (x : H) : W.S x 0=0 := rfl
@[simp] lemma S_succ (x : H) (n : ℕ) : W.S x (n+1)=(W.w n:ℂ)*x n := rfl
lemma S_norm : ‖W.S‖≤W.M := LinearMap.mkContinuous_norm_le _ W.M_pos.le _
lemma S_pow_bound (n : ℕ) : ‖W.S^n‖≤W.M^n :=
  by
  cases n with
  | zero =>
    simp only [pow_zero]
    change ‖ContinuousLinearMap.id ℂ H‖≤1
    exact ContinuousLinearMap.norm_id_le
  | succ n => exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) W.S_norm _)
end Weights
end
end Bourhim
