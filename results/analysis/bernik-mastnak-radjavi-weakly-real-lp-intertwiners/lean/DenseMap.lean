import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.NormNum
namespace BMR
open scoped ENNReal
open Filter
noncomputable section
abbrev SeqLp (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normalized fundamental biorthogonal system, supplied by the
Ovsepian-Pełczyński theorem for a separable infinite-dimensional Banach
space. Normalizing the vectors does not change their algebraic span. -/
structure Bio (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  v : ℕ → F
  phi : ℕ → (F →L[ℝ] ℝ)
  norm_v : ∀ n, ‖v n‖=1
  biorth : ∀ i j, phi i (v j) = if i=j then 1 else 0
  dense : Dense (Submodule.span ℝ (Set.range v) : Set F)

variable (p : ℝ≥0∞) [Fact (1≤p)] [CompleteSpace F]

def weight (n : ℕ) : ℝ := (1/2)^n
lemma weight_pos (n : ℕ) : 0<weight n := by unfold weight; positivity
lemma weight_summable : Summable weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)

def evalOp (n : ℕ) : SeqLp p →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) p n
lemma evalOp_apply (n : ℕ) (x : SeqLp p) : evalOp p n x = x n := rfl
lemma evalOp_bound (n : ℕ) : ‖evalOp p n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [evalOp_apply,one_mul] using lp.norm_apply_le_norm
    (zero_lt_one.trans_le (show 1≤p from Fact.out)).ne' x n

def term (B : Bio F) (n : ℕ) : SeqLp p →L[ℝ] F :=
  weight n • (evalOp p n).smulRight (B.v n)
lemma term_apply (B : Bio F) (n : ℕ) (x : SeqLp p) :
    term p B n x = (weight n*x n) • B.v n := by
  simp [term,evalOp_apply,smul_smul]
lemma term_bound (B : Bio F) (n : ℕ) : ‖term p B n‖ ≤ weight n := by
  rw [term,norm_smul,ContinuousLinearMap.norm_smulRight_apply,B.norm_v,mul_one,
    Real.norm_eq_abs,abs_of_pos (weight_pos n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (evalOp_bound p n) (weight_pos n).le

lemma term_summable (B : Bio F) : Summable (term p B) :=
  weight_summable.of_norm_bounded (term_bound p B)

def denseMap (B : Bio F) : SeqLp p →L[ℝ] F := ∑' n, term p B n
lemma denseMap_apply (B : Bio F) (x : SeqLp p) :
    denseMap p B x = ∑' n, (weight n*x n) • B.v n := by
  change ContinuousLinearMap.apply ℝ F x (∑' n, term p B n) = _
  rw [ContinuousLinearMap.map_tsum _ (term_summable p B)]
  simp only [ContinuousLinearMap.apply_apply,term_apply]

lemma denseMap_series_summable (B : Bio F) (x : SeqLp p) :
    Summable (fun n => (weight n*x n) • B.v n) := by
  simpa only [ContinuousLinearMap.apply_apply,term_apply] using
    (ContinuousLinearMap.apply ℝ F x).summable (term_summable p B)

lemma denseMap_single (B : Bio F) (n : ℕ) :
    denseMap p B (lp.single p n ((weight n)⁻¹)) = B.v n := by
  rw [denseMap_apply,tsum_eq_single n]
  · simp [lp.coeFn_single,(weight_pos n).ne']
  · intro j hj
    simp [lp.coeFn_single,hj]

lemma denseMap_coeff (B : Bio F) (x : SeqLp p) (n : ℕ) :
    B.phi n (denseMap p B x) = weight n*x n := by
  rw [denseMap_apply,ContinuousLinearMap.map_tsum _ (denseMap_series_summable p B x),
    tsum_eq_single n]
  · simp [map_smul,B.biorth,smul_eq_mul]
  · intro j hj
    simp [map_smul,B.biorth,Ne.symm hj,smul_eq_mul]

lemma denseMap_injective (B : Bio F) : Function.Injective (denseMap p B) := by
  intro x y he
  apply lp.ext
  funext n
  have H := congrArg (B.phi n) he
  rw [denseMap_coeff,denseMap_coeff] at H
  exact mul_left_cancel₀ (weight_pos n).ne' H

lemma denseMap_dense (B : Bio F) : DenseRange (denseMap p B) := by
  have H : Submodule.span ℝ (Set.range B.v) ≤ (denseMap p B).toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro z ⟨n,rfl⟩
    exact ⟨lp.single p n ((weight n)⁻¹),denseMap_single p B n⟩
  exact B.dense.mono H
end
end BMR
