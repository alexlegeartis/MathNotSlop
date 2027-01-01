import Matrix
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace HardyShift
noncomputable section
abbrev H2 := lp (fun _ : ℕ => ℂ) 2
abbrev Op := H2 →L[ℂ] H2
def e (i : ℕ) : H2 := lp.single 2 i (1 : ℂ)
lemma dense_e : Dense (↑(Submodule.span ℂ (Set.range e)) : Set H2) := by
  let B : HilbertBasis ℕ ℂ H2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have he : e = ⇑B := by
    funext i
    exact B.repr_symm_single i
  rw [he]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr B.dense_span

lemma coordinate (x : H2) (j : ℕ) : inner ℂ x (e j) = conj (x j) := by
  rw [e, lp.inner_single_right, RCLike.inner_apply, one_mul]

lemma power_shift {S : Op} (hs : ∀ i, S (e i) = e (i+1)) (n j : ℕ) :
    (S^n) (e j) = e (n+j) := by
  induction n with
  | zero => rw [pow_zero,zero_add]; rfl
  | succ n ih =>
    rw [pow_succ']
    change S ((S^n) (e j)) = _
    rw [ih,hs,show n+j+1 = n.succ+j by omega]

def shifted (S C : Op) (n : ℕ) : Op := (ContinuousLinearMap.adjoint S)^n * C * S^n

lemma shifted_entry {S : Op} (hs : ∀ i, S (e i) = e (i+1)) (C : Op) (n j k : ℕ) :
    inner ℂ (shifted S C n (e j)) (e k) = conj (C (e (n+j)) (n+k)) := by
  have ha : (ContinuousLinearMap.adjoint S)^n = ContinuousLinearMap.adjoint (S^n) := by
    rw [← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,star_pow]
  unfold shifted
  rw [ha]
  change inner ℂ (ContinuousLinearMap.adjoint (S^n) (C ((S^n) (e j)))) (e k) = _
  rw [ContinuousLinearMap.adjoint_inner_left,power_shift hs,power_shift hs,coordinate]

lemma contraction_pow (S : Op) (h : ‖S‖ ≤ 1) (n : ℕ) : ‖S^n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_mul ih h (norm_nonneg _) zero_le_one).trans (by simp))

lemma shift_wot {S : Op} (hs : ∀ i, S (e i) = e (i+1)) (hn : ‖S‖ ≤ 1)
    (C : Op) (h : ∀ j k : ℕ, Tendsto (fun n : ℕ => C (e (n+j)) (n+k)) atTop (𝓝 0))
    (x y : H2) : Tendsto (fun n => inner ℂ (shifted S C n x) y) atTop (𝓝 0) := by
  refine DiskEscape.weak_of_matrix e dense_e (shifted S C) (C := ‖C‖) ?_ ?_ x y
  · intro n
    have hA : ‖ContinuousLinearMap.adjoint S‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hn
    have hB := (norm_mul_le ((ContinuousLinearMap.adjoint S)^n) C).trans
      (mul_le_mul_of_nonneg_right (contraction_pow _ hA n) (norm_nonneg C))
    unfold shifted
    exact (norm_mul_le _ _).trans ((mul_le_mul hB (contraction_pow _ hn n)
      (norm_nonneg _) (by simp)).trans (by simp))
  · intro j k
    simp_rw [shifted_entry hs]
    simpa only [map_zero,Function.comp_def] using
      (Complex.continuous_conj.continuousAt.tendsto.comp (h j k))
end
end HardyShift
