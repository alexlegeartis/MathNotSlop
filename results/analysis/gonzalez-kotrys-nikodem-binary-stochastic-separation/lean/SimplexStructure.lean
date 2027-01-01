import SharpResult
import Mathlib.LinearAlgebra.AffineSpace.Independent
open Finset Set Filter MeasureTheory
noncomputable section
namespace StochSep.Simplex

lemma vertex_sum {d : ℕ} (a : Fin (d+1)→ℝ) (i : Fin d) :
    (∑ j,a j • vertex j) i=a i.succ := by
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vertex,mul_ite,mul_one,mul_zero,eq_comm]

theorem bary_reconstruct {d : ℕ} (x : Fin d→ℝ) : ∑ j,bary x j • vertex j=x := by
  ext i
  rw [vertex_sum]
  simp [bary]

theorem simplex_hull (d : ℕ) : D d=convexHull ℝ (Set.range (vertex (d:=d))) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [←bary_reconstruct x]
    exact (convex_convexHull ℝ _).sum_mem
      (fun j _=>bary_nonneg hx j) (bary_sum x)
      (fun j _=>subset_convexHull ℝ _ (Set.mem_range_self j))
  · apply convexHull_min _ (D_convex d)
    rintro x ⟨j,rfl⟩
    exact vertex_mem j

theorem vertex_independent (d : ℕ) : AffineIndependent ℝ (vertex (d:=d)) := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ (vertex (d:=d))).2
  intro a b ha hb h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha,
    Finset.affineCombination_eq_linear_combination _ _ _ hb] at h
  have H (j : Fin d) : a j.succ=b j.succ := by
    have H := congrFun h j
    rwa [vertex_sum,vertex_sum] at H
  funext j
  refine Fin.cases ?_ H j
  rw [Fin.sum_univ_succ] at ha hb
  have E : (∑ j : Fin d,a j.succ)=(∑ j : Fin d,b j.succ) := sum_congr rfl fun j _=>H j
  linarith

end StochSep.Simplex
