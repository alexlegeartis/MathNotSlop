import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
namespace Sofi
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
def AbsSumming (T : E →L[ℝ] F) : Prop :=
  ∀ u : ℕ → E, (∀ φ : E →L[ℝ] ℝ, Summable (fun i => |φ (u i)|)) →
    Summable (fun i => ‖T (u i)‖)
lemma AbsSumming.post {T : E →L[ℝ] F} (h : AbsSumming T) (S : F →L[ℝ] G) :
    AbsSumming (S.comp T) := by
  intro u hu
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => S.le_opNorm (T (u i)))
    ((h u hu).mul_left ‖S‖)
variable [CompleteSpace E]
local notation "SeqOne" => lp (fun _ : ℕ => ℝ) 1
lemma one_sum (x : SeqOne) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) x
lemma seq_bound (z : ℕ → E) (C : ℝ) (h : ∀ i, ‖z i‖ ≤ C) (x : SeqOne) (i : ℕ) :
    ‖x i • z i‖ ≤ C * ‖x i‖ := by
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
lemma seq_sum (z : ℕ → E) (C : ℝ) (h : ∀ i, ‖z i‖ ≤ C) (x : SeqOne) :
    Summable (fun i => ‖x i • z i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (seq_bound z C h x)
    ((one_sum x).mul_left C).summable
def sequenceOp (z : ℕ → E) (C : ℝ) (_hC : 0 ≤ C) (h : ∀ i, ‖z i‖ ≤ C) :
    SeqOne →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x : SeqOne => ∑' i, x i • z i
      map_add' := by
        intro x y
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (seq_sum z C h x).of_norm.tsum_add (seq_sum z C h y).of_norm
      map_smul' := by
        intro c x
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact Summable.tsum_const_smul c (seq_sum z C h x).of_norm }
    C (fun x => by
      change ‖∑' i, x i • z i‖ ≤ C * ‖x‖
      exact (norm_tsum_le_tsum_norm (seq_sum z C h x)).trans
        ((seq_sum z C h x).tsum_le_tsum (seq_bound z C h x)
          ((one_sum x).mul_left C).summable |>.trans_eq ((one_sum x).mul_left C).tsum_eq))
lemma sequenceOp_single (z : ℕ → E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖z i‖ ≤ C) (i : ℕ) :
    sequenceOp z C hC h (lp.single 1 i 1) = z i := by
  change (∑' j, (lp.single 1 i 1 : SeqOne) j • z j) = z i
  rw [tsum_eq_single i]
  · rw [lp.single_apply_self, one_smul]
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj, zero_smul]
end
end Sofi
