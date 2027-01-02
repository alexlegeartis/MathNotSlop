import GraphCert
import GraphGeometry
open Matrix Finset Affine
namespace Edmonds.Cert
noncomputable section
def A : Matrix J J ℝ := (Int.castRingHom ℝ).mapMatrix az
lemma A_apply (i j : J) : A i j=(az i j:ℝ) := rfl
lemma A_graph : GraphData A 5 := by
  constructor
  · intro i j
    simp only [A_apply,az_sym i j]
  · intro i
    simp only [A_apply,az_loop,Int.cast_zero]
  · intro i j
    rcases az_bin i j with H|H <;> simp [A_apply,H]
  · intro i
    simp only [A_apply,←Int.cast_sum,az_row,Int.cast_ofNat]
lemma A_walk (n : ℕ) (i j : J) : (A^n) i i=(A^n) j j := by
  have H : A^n=(Int.castRingHom ℝ).mapMatrix (az^n) := (map_pow _ _ _).symm
  rw [H]
  change ((az^n) i i:ℝ)=((az^n) j j:ℝ)
  rw [az_walk n i j]
lemma not_trans : ¬GraphTransitive A := by
  intro h
  obtain ⟨e,he,ha⟩ := h 1 0
  have edge (i j : J) (hij : az i j=1) : az (e i) (e j)=1 := by
    have H := ha i j
    rw [A_apply,A_apply,hij,Int.cast_one] at H
    exact_mod_cast H
  obtain ⟨h14,h17,h111,h47,h411,h711⟩ := clique
  apply no_clique0 (e 4) (e 7) (e 11)
  refine ⟨e.injective.ne (by decide),e.injective.ne (by decide),e.injective.ne (by decide),?_,?_,?_,
    edge 4 7 h47,edge 4 11 h411,edge 7 11 h711⟩
  · rw [←he]; exact edge 1 4 h14
  · rw [←he]; exact edge 1 7 h17
  · rw [←he]; exact edge 1 11 h111
/-- Actual 11-dimensional Euclidean simplex, edge squares exactly 1 and 11/10,
with every perimeter center and incenter and circumcenter equal to the centroid. -/
theorem version3_false :
    ∃ s : Simplex ℝ (VSpace 12) 11,
      (∀ i j,i≠j → dist (s.points i) (s.points j)^2=1+(1/10:ℝ)*A i j) ∧
      VertexUniform s.points ∧ s.incenter=s.centroid ∧ s.circumcenter=s.centroid ∧
      (∀ q : ℕ,PerimPoint s.points q=s.centroid) ∧ ¬Equifacetal s.points := by
  haveI : NeZero (11:ℕ) := ⟨by decide⟩
  obtain ⟨s,hD,hu,hi,hC,hn⟩ := graph_simplex (d:=11) A_graph
    (by norm_num : (0:ℝ)<1/10) (by norm_num : (1/10:ℝ)*5<1) A_walk not_trans
  refine ⟨s,hD,hu,hi,hC,?_ ,hn⟩
  intro q
  exact (perim_bary hu q 0 1 2 (by decide) (by decide) (by decide) s.independent.injective).trans
    (bary_centroid s.points)
end
end Edmonds.Cert
