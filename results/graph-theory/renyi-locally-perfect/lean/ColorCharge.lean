import Frame
open scoped BigOperators RealInnerProductSpace
namespace LocalRenyi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem orthogonal_class_bound (P : ι → E →ₗ[ℝ] E)
    (hs : ∀ i, Symm (P i)) (hp : ∀ i x,P i (P i x)=P i x)
    (s : Finset ι) (ho : ∀ i∈s, ∀ j∈s, i≠j → ∀ x, P i (P j x)=0)
    (x : E) : ∑ i∈s, ‖P i x‖^2≤‖x‖^2 := by
  classical
  let T := ∑ i∈s, ‖P i x‖^2
  have C : ⟪x,∑ i∈s, P i x⟫=T := by
    simp only [inner_sum,T]
    apply Finset.sum_congr rfl
    intro i _
    rw [← real_inner_self_eq_norm_sq,hs,hp]
  have S : ‖∑ i∈s,P i x‖^2=T := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,T]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact real_inner_self_eq_norm_sq _
    · intro j hj hjne
      rw [hs,ho j hj i hi hjne,inner_zero_right]
  have F := real_inner_le_norm x (∑ i∈s, P i x)
  rw [C] at F
  have hT : 0≤T := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  change T≤‖x‖^2
  by_contra! h
  have hTpos := (sq_nonneg ‖x‖).trans_lt h
  have Q := pow_le_pow_left₀ hT F 2
  rw [mul_pow,S] at Q
  nlinarith only [Q,mul_lt_mul_of_pos_right h hTpos]

theorem neighbor_charge {κ : Type*} [Fintype κ] [DecidableEq ι]
    (P : ι → E →ₗ[ℝ] E) (hs : ∀ i, Symm (P i)) (hp : ∀ i x,P i (P i x)=P i x)
    (a : ι → ℝ) (i : ι) (N : Finset ι) (width : ℝ) (hw : 0≤width)
    (classes : κ → Finset ι) (hi : i∉N) (subN : ∀ k,classes k⊆N)
    (colors : ∀ k,∀ j∈classes k,∀ j'∈classes k,j≠j' → ∀ x,P j (P j' x)=0)
    (zeroOutside : ∀ j, j≠i → j∉N → ∀ x,P j (P i x)=0)
    (multiplicity : ∀ j∈N,a j=width*(∑ k, if j∈classes k then (1:ℝ) else 0))
    (budget : a i+width*Fintype.card κ≤1)
    (Y : E) (hY : P i Y=Y) :
    ∑ j, a j*‖P j Y‖^2≤‖Y‖^2 := by
  classical
  have H (j : ι) (hj : j≠i) (hz : j∉N) : P j Y=0 := by
    conv_lhs => rw [← hY]
    exact zeroOutside j hj hz Y
  have decomp : (∑ j, a j*‖P j Y‖^2) = a i*‖Y‖^2+
      (∑ j∈N,a j*‖P j Y‖^2) := by
    calc
      _ = ∑ j∈insert i N, a j*‖P j Y‖^2 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have H' := fun t => hj (Finset.mem_insert.2 t)
        simp [H j (fun h => H' (Or.inl h)) (fun h => H' (Or.inr h))]
      _ = _ := by rw [Finset.sum_insert hi,hY]
  have F : (∑ j∈N,a j*‖P j Y‖^2) = width*(∑ k, ∑ j∈classes k, ‖P j Y‖^2) := by
    calc
      _ = ∑ j∈N, width * ∑ k, if j∈classes k then ‖P j Y‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [multiplicity j hj,mul_assoc,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        by_cases H : j∈classes k <;> simp [H]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        symm
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter]
        exact ⟨fun h=>⟨subN k h,h⟩,And.right⟩
  rw [decomp,F]
  have Q : ∑ k, ∑ j∈classes k, ‖P j Y‖^2 ≤ (Fintype.card κ:ℝ)*‖Y‖^2 := by
    simpa [nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k∈(Finset.univ : Finset κ)) => orthogonal_class_bound P hs hp _ (colors k) Y)
  nlinarith only [mul_le_mul_of_nonneg_left Q hw,mul_le_mul_of_nonneg_right budget (sq_nonneg ‖Y‖)]

#print axioms orthogonal_class_bound
#print axioms neighbor_charge
end LocalRenyi
