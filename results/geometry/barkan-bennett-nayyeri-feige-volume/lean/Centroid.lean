import AugBounds
namespace BBN
open Matrix Finset
open scoped RealInnerProductSpace BigOperators

noncomputable def centroid {d : Nat} (p : Fin (d+1)→ED d) : ED d :=
    (1/(d+1:ℝ)) • ∑ i,p i

theorem sum_centered {d : Nat} (p : Fin (d+1)→ED d) :
    ∑ i, (p i-centroid p)=0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  unfold centroid
  rw [smul_smul]
  push_cast
  rw [mul_one_div_cancel (by positivity : (d+1:ℝ)≠0),one_smul,sub_self]

theorem sum_pair_sq_centered {d : Nat} (q : Fin (d+1)→ED d) (hq : ∑ i,q i=0) :
    ∑ i, ∑ j, ‖q i-q j‖^2=2*(d+1:ℝ)*∑ i, ‖q i‖^2 := by
  have H (i : Fin (d+1)) :
      (∑ j, ‖q i-q j‖^2) = (d+1:ℝ)*‖q i‖^2 + ∑ j,‖q j‖^2 := by
    simp_rw [norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum,←inner_sum,hq,inner_zero_right,mul_zero,sub_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  simp_rw [H,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem diameter_pair_bound {d : Nat} (p : Fin (d+1)→ED d)
    (h : ∀ i j, ‖p i-p j‖≤2) :
    (∑ i, ∑ j, ‖p i-p j‖^2)≤4*(d+1:ℝ)*d := by
  have H (i : Fin (d+1)) : (∑ j,‖p i-p j‖^2)≤4*(d:ℝ) := by
    have H₀ : (∑ j, ‖p i-p j‖^2) = ∑ j ∈ (univ : Finset (Fin (d+1))).erase i,‖p i-p j‖^2 := by
      have hh := Finset.sum_erase_add (univ : Finset (Fin (d+1))) (fun j=>‖p i-p j‖^2) (mem_univ i)
      simpa using hh.symm
    rw [H₀]
    calc
      _ ≤ ∑ _ ∈ (univ : Finset (Fin (d+1))).erase i,(4:ℝ) := by
        apply sum_le_sum
        intro j hj
        have K := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
        norm_num at K
        exact K
      _ = _ := by simp [Finset.card_erase_of_mem (mem_univ i)]; ring
  calc
    _ ≤ ∑ _ : Fin (d+1),4*(d:ℝ) := sum_le_sum (fun i _=>H i)
    _ = _ := by simp; ring

theorem centered_sum_bound {d : Nat} (p : Fin (d+1)→ED d)
    (h : ∀ i j, ‖p i-p j‖≤2) :
    (∑ i,‖p i-centroid p‖^2)≤2*(d:ℝ) := by
  let q : Fin (d+1)→ED d := fun i=>p i-centroid p
  have hq : ∑ i,q i=0 := sum_centered p
  have H := sum_pair_sq_centered q hq
  have H' := diameter_pair_bound q (by
    intro i j
    change ‖p i-centroid p-(p j-centroid p)‖≤2
    rw [show p i-centroid p-(p j-centroid p)=p i-p j by abel]
    exact h i j)
  rw [H] at H'
  change (∑ i,‖q i‖^2)≤_
  have hpos : (0:ℝ)<2*(d+1:ℝ) := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ ≤ 4*(d+1:ℝ)*d := H'
    _ = _ := by ring

theorem diameter_raw_bound {d : Nat} (p : Fin (d+1)→ED d)
    (h : ∀ i j, ‖p i-p j‖≤2) :
    rawVolume p^2≤(d+1:ℝ)*2^d := by
  let q : Fin (d+1)→ED d := fun i=>p i-centroid p
  have H := centered_leaf_raw_bound q (centered_sum_bound p h)
  have he : rawVolume q=rawVolume p := by
    apply raw_eq_of_gram_eq
    congr 1
    funext i
    change (p i.succ-centroid p)-(p 0-centroid p)=p i.succ-p 0
    abel
  rwa [he] at H

#print axioms centered_sum_bound
#print axioms diameter_raw_bound
end BBN
