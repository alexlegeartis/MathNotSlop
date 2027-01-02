import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
open Matrix Module
namespace AreaScale
variable {ι K L : Type*} [Fintype ι] [Field K] [Field L] [Algebra K L]
lemma rank_down (A : Matrix ι ι K) : A.rank ≤ (A.map (algebraMap K L)).rank := by
  classical
  obtain ⟨V,U,e,_,_,h⟩ := A.exists_rank_normal_form
  let f : Fin A.rank → ι := fun i => e.symm (.inl i)
  have key : ((V*A*U).map (algebraMap K L)).submatrix f f = (1 : Matrix (Fin A.rank) (Fin A.rank) L) := by
    ext i j
    rw [h]
    simp [Matrix.submatrix_apply,Matrix.map_apply,f,Matrix.one_apply,apply_ite]
  have hh := ((V*A*U).map (algebraMap K L)).rank_submatrix_le f f
  rw [key,Matrix.rank_one,Fintype.card_fin,Matrix.map_mul,Matrix.map_mul] at hh
  exact hh.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
lemma factor (A : Matrix ι ι K) (hskew : ∀ u v, A u v = -A v u)
    (h2 : (2:K)≠0) (r : ℕ) (hr : (A.map (algebraMap K L)).rank ≤ r) :
    ∃ a b : ι → Fin r → K, ∀ u v, A u v = ∑ i, (a u i*b v i-a v i*b u i) := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let d := finrank K S
  have hd : d ≤ r := by
    have hx := (rank_down (L := L) A).trans hr
    rwa [Matrix.rank_eq_finrank_span_cols] at hx
  let B := Module.finBasis K S
  let cols : ι → S := fun v => ⟨A.col v,Submodule.subset_span (Set.mem_range_self v)⟩
  let a := fun (u : ι) (i : Fin d) => (B i).val u
  let b := fun (v : ι) (i : Fin d) => B.repr (cols v) i
  have ev (u v : ι) : ∑ i, a u i*b v i = A u v := by
    have eq := congrArg (fun w : S => w.val u) (B.sum_repr (cols v))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (a u i) (b v i))).trans eq
  let e : Fin d → Fin r := Fin.castLE hd
  have inj : Function.Injective e := fun i j h => Fin.ext (congrArg (fun x : Fin r => x.val) h)
  let aa := fun u => Function.extend e (a u) (fun _ => 0)
  let bb := fun u => Function.extend e (b u) (fun _ => 0)
  have pad (u v : ι) : ∑ i, aa u i * bb v i = A u v := by
    rw [← ev u v]
    symm
    refine Fintype.sum_of_injective e inj _ _ ?_ ?_
    · intro j hj
      unfold aa; rw [Function.extend_apply' _ _ _ hj,zero_mul]
    · intro i
      simp [aa,bb,inj.extend_apply]
  refine ⟨fun u i => aa u i / 2,bb,?_⟩
  intro u v
  simp only [div_mul_eq_mul_div,← sub_div,← Finset.sum_div,Finset.sum_sub_distrib,pad]
  rw [eq_div_iff h2]
  linear_combination hskew u v
end AreaScale
