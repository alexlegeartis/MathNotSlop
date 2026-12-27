module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The diagonal and its perturbation
Lean index `i` denotes coordinate `n = i+1` in the paper.
-/

@[expose] public section
noncomputable section

open scoped lp ENNReal InnerProductSpace
open InnerProductSpace

namespace Weiss

abbrev H := ℓ²(ℕ, ℝ)
abbrev HC := ℓ²(ℕ, ℂ)

def a (i : ℕ) : ℝ := 1 / 2 / 2 ^ i

lemma a_pos (i : ℕ) : 0 < a i := by unfold a; positivity
lemma sum_a : HasSum a 1 := hasSum_geometric_two' 1

lemma a_le (i : ℕ) : a i ≤ 1 :=
  le_hasSum sum_a i fun j _ => (a_pos j).le

lemma a_succ (i : ℕ) : a (i+1) = a i / 2 := by
  simp [a, pow_succ, div_div]

lemma harmonic (c : ℝ) (hc : 0 < c) :
    ¬ Summable (fun i : ℕ => c / ((i : ℝ) + 1)) := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine (h.mul_left c⁻¹).congr fun i => ?_
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp

section Generic

variable {𝕜 : Type} [RCLike 𝕜]

lemma squares (x : ℓ²(ℕ, 𝕜)) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by simp) x

def vector (f : ℕ → 𝕜) (h : Summable (fun i => ‖f i‖ ^ 2)) : ℓ²(ℕ, 𝕜) :=
  ⟨f, (memℓp_gen_iff (by simp)).mpr (by simpa using h)⟩

def unitVec (𝕜 : Type) [RCLike 𝕜] (i : ℕ) : ℓ²(ℕ, 𝕜) := lp.single 2 i 1

@[simp] lemma unitVec_self (i : ℕ) : unitVec 𝕜 i i = 1 := lp.single_apply_self ..
@[simp] lemma unitVec_ne {i j : ℕ} (h : j ≠ i) : unitVec 𝕜 i j = 0 :=
  lp.single_apply_ne _ _ _ h

@[simp] lemma unitVec_norm (i : ℕ) : ‖unitVec 𝕜 i‖ = 1 := by
  rw [unitVec, lp.norm_single (by norm_num), norm_one]

@[simp] lemma basis_inner (i : ℕ) (x : ℓ²(ℕ, 𝕜)) : inner 𝕜 (unitVec 𝕜 i) x = x i := by
  simp [unitVec, lp.inner_single_left]

lemma coord_bound (x : ℓ²(ℕ, 𝕜)) (i : ℕ) : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) x i) _

lemma coord_sum (u : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜)) (i : ℕ) :
    HasSum (fun k => ‖u k i‖ ^ 2) 1 := by
  convert (u.hasSum_norm_inner_sq (unitVec 𝕜 i)) using 1
  · funext k
    rw [norm_inner_symm, basis_inner]
  · simp

lemma smul_bound (d : ℕ → 𝕜) {C : ℝ} (h : ∀ i, ‖d i‖ ≤ C) (i : ℕ) :
    ‖d i • ContinuousLinearMap.id 𝕜 𝕜‖ ≤ C := by
  simpa [norm_smul] using h i

def diag (d : ℕ → 𝕜) {C : ℝ} (h : ∀ i, ‖d i‖ ≤ C) :
    ℓ²(ℕ, 𝕜) →L[𝕜] ℓ²(ℕ, 𝕜) :=
  lp.mapCLM 2 (fun i => d i • ContinuousLinearMap.id 𝕜 𝕜)
    ((norm_nonneg _).trans (h 0)) (smul_bound d h)

@[simp] lemma diag_apply (d : ℕ → 𝕜) {C : ℝ} (h : ∀ i, ‖d i‖ ≤ C)
    (x : ℓ²(ℕ, 𝕜)) (i : ℕ) : diag d h x i = d i * x i := rfl

lemma diag_bound (d : ℕ → 𝕜) {C : ℝ} (h : ∀ i, ‖d i‖ ≤ C) :
    ‖diag d h‖ ≤ C :=
  lp.norm_mapCLM_le 2 (fun i => d i • ContinuousLinearMap.id 𝕜 𝕜)
    ((norm_nonneg _).trans (h 0)) (smul_bound d h)

end Generic

lemma sq_summable : Summable (fun i => a i / ((i : ℝ)+1)) := by
  refine Summable.of_nonneg_of_le (fun i => div_nonneg (a_pos i).le (by positivity))
    (fun i => div_le_self (a_pos i).le (by simp)) sum_a.summable

def b : H := vector (fun i => Real.sqrt (a i / ((i : ℝ) + 1))) (by
  refine sq_summable.congr fun i => ?_
  have := a_pos i
  simp [Real.sq_sqrt (show 0 ≤ a i / ((i : ℝ)+1) by positivity)])

lemma b_sq (i : ℕ) : b i ^ 2 = a i / ((i : ℝ)+1) :=
  Real.sq_sqrt (div_nonneg (a_pos i).le (by positivity))

lemma b_pos (i : ℕ) : 0 < b i :=
  Real.sqrt_pos.2 (div_pos (a_pos i) (by positivity))

def L : H →L[ℝ] H :=
  diag a (C := 1) fun i => by rw [Real.norm_of_nonneg (a_pos i).le]; exact a_le i

def B : H →L[ℝ] H := L + rankOne ℝ b b

@[simp] lemma L_apply (x : H) (i : ℕ) : L x i = a i * x i := rfl
lemma B_apply (x : H) (i : ℕ) :
    B x i = a i * x i + inner ℝ b x * b i := rfl

lemma B_entry (j i : ℕ) : B (unitVec ℝ j) i = a i * unitVec ℝ j i + b j * b i := by
  rw [B_apply, real_inner_comm, basis_inner]

lemma B_entry_le (j i : ℕ) : b j * b i ≤ B (unitVec ℝ j) i := by
  rw [B_entry]
  obtain rfl | h := eq_or_ne i j
  · simpa using (a_pos i).le
  · simp [h]

lemma B_column_lower (i : ℕ) :
    b 0 ^ 2 * (a i / ((i : ℝ)+1)) ≤ ‖B (unitVec ℝ i)‖ ^ 2 := by
  rw [← b_sq, mul_comm, ← mul_pow]
  refine le_trans ?_ (coord_bound _ 0)
  rw [Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (mul_pos (b_pos i) (b_pos 0)).le (B_entry_le i 0) 2

end Weiss
