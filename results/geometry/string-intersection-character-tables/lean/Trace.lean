import Regular
namespace StringIP
open Matrix Finset
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
local instance (U : Subgroup G) : Fintype U := Fintype.ofFinite U
lemma trace_P (U:Subgroup G) : Matrix.trace (P U)= (Nat.card G:ℝ)/(Nat.card U:ℝ) := by
  unfold Matrix.trace Matrix.diag
  simp only [P_apply,mul_inv_cancel,Subgroup.one_mem,if_true,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,div_eq_mul_inv]
lemma row_prod (U V:Subgroup G) (i:G) :
    (∑ j:G, P U i j * P V j i) =
      ((Nat.card U:ℝ)⁻¹ * (Nat.card V:ℝ)⁻¹) * (Nat.card ↥(U⊓V):ℝ) := by
  classical
  rw [←row_card (U⊓V) i,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [P_apply,P_apply,inverse_mem_iff V j i]
  change ((if i*j⁻¹∈U then _ else 0) * (if i*j⁻¹∈V then _ else 0)) = _
  rw [Subgroup.mem_inf]
  by_cases hU : i*j⁻¹∈U <;> by_cases hV : i*j⁻¹∈V <;> simp [hU,hV]
lemma trace_PP (U V:Subgroup G) :
    Matrix.trace (P U * P V) =
      (Nat.card G:ℝ)*(Nat.card ↥(U⊓V):ℝ)/((Nat.card U:ℝ)*(Nat.card V:ℝ)) := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,row_prod,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card (α:=G)]
  ring
lemma gen_inter_le {n:ℕ} (r:Fin n→G) (I J:Finset (Fin n)) :
    gen r (I∩J) ≤ gen r I ⊓ gen r J :=
  le_inf (gen_mono Finset.inter_subset_left) (gen_mono Finset.inter_subset_right)
lemma trace_test {n:ℕ} (r:Fin n→G) (I J:Finset (Fin n)) :
    gen r I ⊓ gen r J = gen r (I∩J) ↔
      Matrix.trace (P (gen r I)*P (gen r J))*Matrix.trace (P (gen r (I∩J))) =
        Matrix.trace (P (gen r I))*Matrix.trace (P (gen r J)) := by
  rw [trace_PP,trace_P,trace_P,trace_P]
  have hG : (Nat.card G:ℝ)≠0 := by exact_mod_cast Nat.card_pos.ne'
  have hI := (card_posR (gen r I)).ne'
  have hJ := (card_posR (gen r J)).ne'
  have hK := (card_posR (gen r (I∩J))).ne'
  constructor
  · intro h; rw [h]; field_simp [hI,hJ,hK]
  · intro h
    field_simp [hI,hJ,hK] at h
    have H : (Nat.card ↥(gen r I ⊓ gen r J):ℝ) = Nat.card (gen r (I∩J)) := by
      exact h
    have H' : Nat.card ↥(gen r I ⊓ gen r J) = Nat.card (gen r (I∩J)) := by exact_mod_cast H
    exact (Subgroup.eq_of_le_of_card_ge (gen_inter_le r I J) H'.le).symm
end
end StringIP
