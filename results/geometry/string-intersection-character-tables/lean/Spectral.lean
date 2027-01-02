import Projection
namespace StringIP
open Matrix Finset
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {n:ℕ}
def D (r : Fin n→G) (I : Finset (Fin n)) : Matrix G G ℝ := ∑ j ∈ I, (1-L (r j))
lemma D_mulVec (r:Fin n→G) (I:Finset (Fin n)) (v:G→ℝ) (x:G) :
    (D r I).mulVec v x = ∑ j∈I, (v x-v ((r j)⁻¹*x)) := by
  rw [D,Matrix.sum_mulVec]
  simp only [Finset.sum_apply,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply,L_mulVec]
lemma energy_one (g:G) (v:G→ℝ) :
    2*(∑ x:G,v x*(v x-v (g⁻¹*x))) = ∑ x:G,(v x-v (g⁻¹*x))^2 := by
  have E : (∑ x:G,v (g⁻¹*x)^2) = ∑ x:G,v x^2 :=
    Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x=>v x^2)
  rw [Finset.mul_sum]
  calc (∑ x:G,2*(v x*(v x-v (g⁻¹*x)))) =
      ∑ x:G,((v x-v (g⁻¹*x))^2 + v x^2 - v (g⁻¹*x)^2) := by apply Finset.sum_congr rfl; intro x _; ring
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,E]; ring
lemma energy (r:Fin n→G) (I:Finset (Fin n)) (v:G→ℝ) :
    2*(∑ x:G,v x*(D r I).mulVec v x)=
      ∑ j∈I, ∑ x:G,(v x - v ((r j)⁻¹*x))^2 := by
  simp_rw [D_mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Finset.mul_sum] using energy_one (r j) v
lemma D_nonneg (r:Fin n→G) (I:Finset (Fin n)) (v:G→ℝ) :
    0≤ ∑ x:G,v x*(D r I).mulVec v x := by
  have h : 0≤ ∑ j∈I, ∑ x:G,(v x - v ((r j)⁻¹*x))^2 :=
    Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  rw [←energy] at h; linarith
lemma D_kernel (r:Fin n→G) (I:Finset (Fin n)) (v:G→ℝ) :
    (D r I).mulVec v=0 ↔ Fixed (gen r I) v := by
  rw [fixed_gen_iff]
  constructor
  · intro H j hj x
    have e := energy r I v
    rw [H] at e
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_mul] at e
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_:j∈I)=>Finset.sum_nonneg (fun x (_:x∈(univ:Finset G))=>sq_nonneg (v x-v ((r j)⁻¹*x))))).mp e.symm j hj
    have q := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x (_:x∈(univ:Finset G))=>sq_nonneg (v x-v ((r j)⁻¹*x)))).mp h (r j*x) (mem_univ _)
    rw [←mul_assoc,inv_mul_cancel,one_mul] at q
    nlinarith
  · intro H
    funext x
    rw [D_mulVec,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have h := H j hj ((r j)⁻¹*x)
    rw [←mul_assoc,mul_inv_cancel,one_mul] at h
    linarith
lemma D_symm (r:Fin n→G) (I:Finset (Fin n)) (hv:Inv r) : (D r I)ᵀ=D r I := by
  ext i j
  simp only [D,Matrix.transpose_apply,Matrix.sum_apply,Matrix.sub_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have h : (r k)⁻¹=r k := by
    exact inv_eq_of_mul_eq_one_right (hv k).1
  have H := congrFun₂ (L_transpose (r k)) i j
  rw [h,Matrix.transpose_apply] at H
  rw [H,Matrix.one_apply,Matrix.one_apply]
  by_cases e : i=j
  · subst j; rfl
  · rw [if_neg e,if_neg (Ne.symm e)]
lemma projector_zero (r:Fin n→G) (I:Finset (Fin n)) (hv:Inv r) :
    (D r I)ᵀ=D r I ∧ (∀ v:G→ℝ,0≤ ∑ x:G,v x*(D r I).mulVec v x) ∧
    (P (gen r I))ᵀ=P (gen r I) ∧ P (gen r I)*P (gen r I)=P (gen r I) ∧
      ∀ v:G→ℝ, (D r I).mulVec v=0 ↔ (P (gen r I)).mulVec v=v := by
  refine ⟨D_symm r I hv,D_nonneg r I,P_transpose _,P_idempotent _,?_⟩
  intro v; rw [D_kernel,fixed_iff_P]
theorem unique_projector (r:Fin n→G) (I:Finset (Fin n)) (Q:Matrix G G ℝ)
    (ht:Qᵀ=Q) (hi:Q*Q=Q)
    (hk:∀ v:G→ℝ, (D r I).mulVec v=0 ↔ Q.mulVec v=v) :
    Q=P (gen r I) := by
  have E (v:G→ℝ) : (D r I).mulVec v=0 ↔ (P (gen r I)).mulVec v=v := by
    rw [D_kernel,fixed_iff_P]
  have eq1 : P (gen r I)*Q=Q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v; rw [←Matrix.mulVec_mulVec]
    apply (E _).mp
    apply (hk _).mpr
    rw [Matrix.mulVec_mulVec,hi]
  have eq2 : Q*P (gen r I)=P (gen r I) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v; rw [←Matrix.mulVec_mulVec]
    apply (hk _).mp
    apply (E _).mpr
    rw [Matrix.mulVec_mulVec,P_idempotent]
  have h := congrArg Matrix.transpose eq1
  rw [Matrix.transpose_mul,ht,P_transpose,eq2] at h
  exact h.symm
end
end StringIP
