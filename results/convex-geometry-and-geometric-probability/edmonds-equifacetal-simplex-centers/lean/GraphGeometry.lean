import GraphPD
import Power
import Gradient
import Perimeter
import Facets
import Mathlib.Geometry.Euclidean.Circumcenter
open Finset Matrix Affine
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
lemma bary_centroid (v : I→V) : bary v=Finset.univ.centroid ℝ v := by
  rw [Finset.centroid_def,affineCombination_eq_linear_combination _ _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ univ_nonempty)]
  simp [bary,comb,gw,centroidWeights]
def GraphTransitive (A : Matrix I I ℝ) : Prop :=
  ∀ i j,∃ e : Equiv.Perm I, e i=j ∧ ∀ x y,A (e x) (e y)=A x y
lemma graph_trans {A : Matrix I I ℝ} {k ε : ℝ} (h : GraphData A k) (he : 0<ε)
    {v : I→V} (hD : ∀ i j,i≠j → dist (v i) (v j)^2=1+ε*A i j) :
    Transitive v → GraphTransitive A := by
  intro ht i j
  obtain ⟨e,heq,ha⟩ := ht i j
  refine ⟨e,heq,?_⟩
  intro x y
  by_cases hxy : x=y
  · subst y; simp [h.loopless]
  have E := congrArg (fun z : ℝ=>z^2) (ha x y)
  rw [hD _ _ (e.injective.ne hxy),hD _ _ hxy] at E
  exact mul_left_cancel₀ he.ne' (add_left_cancel E)
lemma T_row {A : Matrix I I ℝ} {k ε : ℝ} (h : GraphData A k) (i : I) :
    ∑ j,(1-ε • A) i j=1-ε*k := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sum_sub_distrib,←mul_sum,h.row]
  simp [Matrix.one_apply]
lemma T_col {A : Matrix I I ℝ} {k ε : ℝ} (h : GraphData A k) (j : I) :
    ∑ i,(1-ε • A) i j=1-ε*k := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sum_sub_distrib,←mul_sum,h.col]
  simp [Matrix.one_apply]
lemma C_row {A C : Matrix I I ℝ} {k ε : ℝ} (h : GraphData A k) (hk : ε*k<1)
    (hinv : C*(1-ε • A)=1) (i : I) : ∑ j,C i j=(1-ε*k)⁻¹ := by
  have H := congrFun (inverse_rows h.rowVec hinv) i
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,mul_one] at H
  rw [←one_div]
  exact (eq_div_iff (sub_pos.mpr hk).ne').mpr (by rw [mul_comm];exact H)
lemma gram_equidistant {A : Matrix I I ℝ} {k ε : ℝ} (h : GraphData A k)
    {v : I→V} (hg : ∀ i j,inner ℝ (v i) (v j)=(1/2:ℝ)*(1-ε • A) i j) (i j : I) :
    dist (v i) (bary v)=dist (v j) (bary v) := by
  have H (i : I) : inner ℝ (v i) (bary v)=(Fintype.card I:ℝ)⁻¹*((1/2:ℝ)*(1-ε*k)) := by
    unfold bary comb gw
    rw [inner_sum]
    simp only [real_inner_smul_right,hg,←mul_sum,T_row h]
  have Hn (i : I) : ‖v i‖^2=1/2 := by
    rw [←real_inner_self_eq_norm_sq,hg]
    simp [h.loopless]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,norm_sub_sq_real,Hn,H]
lemma graph_circumcenter {d : ℕ} {A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ} {k ε : ℝ}
    (h : GraphData A k) (s : Simplex ℝ V d)
    (hg : ∀ i j,inner ℝ (s.points i) (s.points j)=(1/2:ℝ)*(1-ε • A) i j) :
    s.circumcenter=s.centroid := by
  change s.circumcenter=univ.centroid ℝ s.points
  rw [←bary_centroid]
  exact (s.eq_circumcenter_of_dist_eq (comb_in_span gw_sum)
    (fun i=>gram_equidistant h hg i 0)).symm
/-- Full walk-regular graph theorem: actual d-simplex in R^(d+1), not just an edge matrix. -/
theorem graph_simplex {d : ℕ} [NeZero d] {A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ} {k ε : ℝ}
    (h : GraphData A k) (he : 0<ε) (hk : ε*k<1)
    (hw : ∀ n : ℕ,∀ i j,(A^n) i i=(A^n) j j) (hnt : ¬GraphTransitive A) :
    ∃ s : Simplex ℝ (VSpace (d+1)) d,
      (∀ i j,i≠j → dist (s.points i) (s.points j)^2=1+ε*A i j) ∧
      VertexUniform s.points ∧ s.incenter=s.centroid ∧ s.circumcenter=s.centroid ∧
      ¬ Equifacetal s.points := by
  obtain ⟨v,hv,hg,hD⟩ := graph_realize h he hk
  let s : Simplex ℝ (VSpace (d+1)) d := ⟨v,hv⟩
  obtain ⟨C,hC,hinv⟩ := power_inverse A ε (graph_pd h he.le hk).isUnit
  have hci : C*(1-ε • A)=1 := mul_eq_one_comm.mp hinv
  have hI : s.incenter=s.centroid := gram_gradient s (1-ε • A) C (1-ε*k)⁻¹ (1-ε*k)
    hg hci (T_col h) (C_row h hk hci) (power_diag A hw hC)
  refine ⟨s,hD,graph_uniform v h hD,hI,graph_circumcenter h s hg,?_⟩
  exact fun H=>hnt (graph_trans h he hD ((equi_iff_trans v).mp H))
end
end Edmonds
