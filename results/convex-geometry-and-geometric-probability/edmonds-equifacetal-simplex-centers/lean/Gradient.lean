import Height
import Mathlib.Data.Matrix.Mul
open Finset Affine
namespace Edmonds
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {d : ℕ} [NeZero d]
theorem gram_gradient (s : Simplex ℝ V d) (T C : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (c t : ℝ)
    (gram : ∀ i j, inner ℝ (s.points i) (s.points j) = (1/2:ℝ)*T i j)
    (inv : C*T=1) (col : ∀ j, ∑ k, T k j = t)
    (row : ∀ i, ∑ k, C i k = c) (diag : ∀ i j, C i i = C j j) :
    s.incenter = Finset.univ.centroid ℝ s.points := by
  let r : ℝ := c / (↑(Fintype.card (Fin (d+1))) : ℝ)
  let a := fun i k => 2*(C i k-r)
  let g := fun i => ∑ k, a i k • s.points k
  have az (i) : ∑ k, a i k = 0 := by
    unfold a
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,row,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    have h : (Fintype.card (Fin (d+1)):ℝ) ≠ 0 := by positivity
    unfold r
    rw [mul_comm _ (c / _),div_mul_cancel₀ _ h,sub_self,mul_zero]
  have hg (i) : g i ∈ vectorSpan ℝ (Set.range s.points) := by
    have e : g i = ∑ k, a i k • (s.points k - s.points i) := by
      simp_rw [smul_sub]
      rw [sum_sub_distrib,←Finset.sum_smul,az,zero_smul,sub_zero]
    rw [e]
    apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (Set.mem_range_self k) (Set.mem_range_self i))
  have pairing (i j) : inner ℝ (s.points j) (g i) = (if i=j then 1 else 0) - r*t := by
    rw [real_inner_comm]
    unfold g
    rw [sum_inner]
    calc
      _ = ∑ k, (C i k * T k j - r*T k j) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [real_inner_smul_left,gram]; unfold a; ring
      _ = _ := by rw [sum_sub_distrib,←Matrix.mul_apply,inv,Matrix.one_apply,←Finset.mul_sum,col]
  have edge (i j) (h : i ≠ j) : inner ℝ (s.points i - s.points j) (g i) = 1 := by
    rw [inner_sub_left,pairing,pairing,if_pos rfl,if_neg h];ring
  have normsq (i) : ‖g i‖^2 = a i i := by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (∑ k, a i k • s.points k) (g i) = _
    rw [sum_inner]
    simp_rw [real_inner_smul_left,pairing,mul_sub]
    rw [sum_sub_distrib,←Finset.sum_mul,az,zero_mul,sub_zero]
    simp [mul_ite]
  apply equal_gradient_height s g hg edge
  intro i j
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normsq,normsq]
  unfold a
  rw [diag i j]
end
end Edmonds
