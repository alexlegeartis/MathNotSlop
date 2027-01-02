import Gram
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Matrix Finset
namespace Edmonds
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
structure GraphData (A : Matrix I I ℝ) (k : ℝ) : Prop where
  symmetric : ∀ i j,A i j=A j i
  loopless : ∀ i,A i i=0
  binary : ∀ i j,A i j=0 ∨ A i j=1
  row : ∀ i, ∑ j,A i j=k
lemma GraphData.nonneg {A : Matrix I I ℝ} {k : ℝ} (h : GraphData A k) (i j : I) : 0≤A i j := by
  rcases h.binary i j with H|H <;> simp [H]
lemma GraphData.col {A : Matrix I I ℝ} {k : ℝ} (h : GraphData A k) (j : I) : ∑ i,A i j=k := by
  simpa only [h.symmetric _ j] using h.row j
lemma GraphData.rowVec {A : Matrix I I ℝ} {k : ℝ} (h : GraphData A k) :
    A *ᵥ (fun _=>1)=k • (fun _=>1) := by
  ext i
  simp [mulVec,dotProduct,h.row]
lemma quad_graph {A : Matrix I I ℝ} {k : ℝ} (h : GraphData A k) (x : I→ℝ) :
    x ⬝ᵥ (A *ᵥ x)≤k*(∑ i,x i^2) := by
  have H (i j : I) : 2*(x i*A i j*x j)≤A i j*x i^2+A i j*x j^2 := by
    nlinarith only [mul_nonneg (h.nonneg i j) (sq_nonneg (x i-x j))]
  have L := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>H i j))
  have L1 : (∑ i,∑ j,A i j*x i^2)=k*∑ i,x i^2 := by
    simp only [←sum_mul,h.row,←mul_sum]
  have L2 : (∑ i,∑ j,A i j*x j^2)=k*∑ i,x i^2 := by
    rw [sum_comm]
    simp only [←sum_mul,h.col,←mul_sum]
  simp only [sum_add_distrib,←mul_sum,L1,L2] at L
  have E : x ⬝ᵥ (A *ᵥ x)=∑ i,∑ j,x i*A i j*x j := by
    simp only [dotProduct,mulVec,mul_sum,mul_assoc]
  rw [E]
  linarith only [L]
lemma graph_pd {A : Matrix I I ℝ} {k ε : ℝ} (h : GraphData A k)
    (he : 0≤ε) (hk : ε*k<1) : (1-ε • A).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    by_cases hij : i=j
    · subst j; rfl
    · have hji : j≠i := fun e=>hij e.symm
      simp [Matrix.one_apply,hij,hji,h.symmetric j i]
  · intro x hx
    have H := quad_graph h x
    have S : 0<∑ i,x i^2 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact (sq_pos_of_ne_zero hi).trans_le (single_le_sum (fun j _=>sq_nonneg (x j)) (mem_univ i))
    have L := mul_le_mul_of_nonneg_left H he
    have H0 : 0<(1-ε*k)*(∑ i,x i^2) := mul_pos (sub_pos.mpr hk) S
    have E : x ⬝ᵥ x=∑ i,x i^2 := by simp only [dotProduct,pow_two]
    simp only [star_trivial,sub_mulVec,one_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,E]
    nlinarith only [H0,L]
lemma graph_realize {A : Matrix I I ℝ} {k ε : ℝ} (h : GraphData A k)
    (he : 0<ε) (hk : ε*k<1) :
    ∃ v : I→EuclideanSpace ℝ I, AffineIndependent ℝ v ∧
      (∀ i j,inner ℝ (v i) (v j)=(1/2:ℝ)*(1-ε • A) i j) ∧
      (∀ i j,i≠j → dist (v i) (v j)^2=1+ε*A i j) := by
  let T : Matrix I I ℝ := (1/2:ℝ) • (1-ε • A)
  have hp : T.PosDef := (graph_pd h he.le hk).smul (by norm_num : (0:ℝ)<1/2)
  obtain ⟨v,hv⟩ := realize hp.posSemidef
  have hg : Matrix.gram ℝ v=T := by ext i j; exact hv i j
  have hi : AffineIndependent ℝ v := (linearIndependent_of_posDef_gram (hg.symm ▸ hp)).affineIndependent
  refine ⟨v,hi,hv,?_⟩
  intro i j hij
  rw [dist_eq_norm,norm_sub_sq_real,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,hv,hv,hv]
  simp [T,Matrix.one_apply,hij,h.loopless]
  <;> ring
end
end Edmonds
