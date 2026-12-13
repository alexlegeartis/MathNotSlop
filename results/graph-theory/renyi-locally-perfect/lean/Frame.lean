import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators RealInnerProductSpace
namespace LocalRenyi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

def Symm (P : E →ₗ[ℝ] E) : Prop := ∀ x y, ⟪P x,y⟫=⟪x,P y⟫

omit [Fintype ι] in
theorem pair_bound (L R : ι → E →ₗ[ℝ] E) (Y : ι → E)
    (hsL : ∀ i, Symm (L i)) (hsR : ∀ i, Symm (R i))
    (hcomm : ∀ i j x, L j (R i x)=R i (L j x))
    (hYl : ∀ i, L i (Y i)=Y i) (hYr : ∀ i, R i (Y i)=Y i) (i j : ι) :
    ⟪Y i,Y j⟫ ≤ (‖L j (Y i)‖^2+‖R i (Y j)‖^2)/2 := by
  calc
    _ = ⟪L j (Y i),R i (Y j)⟫ := by
      rw [← hsR,← hcomm,hYr,hsL,hYl]
    _ ≤ ‖L j (Y i)‖*‖R i (Y j)‖ := real_inner_le_norm _ _
    _ ≤ _ := by nlinarith [sq_nonneg (‖L j (Y i)‖-‖R i (Y j)‖)]

theorem synthesis_bound (a : ι → ℝ) (ha : ∀ i, 0≤a i) (L R : ι → E →ₗ[ℝ] E) (Y : ι → E)
    (hsL : ∀ i, Symm (L i)) (hsR : ∀ i, Symm (R i))
    (hcomm : ∀ i j x, L j (R i x)=R i (L j x))
    (hYl : ∀ i, L i (Y i)=Y i) (hYr : ∀ i, R i (Y i)=Y i)
    (chargeL : ∀ i, ∑ j, a j * ‖L j (Y i)‖^2 ≤ ‖Y i‖^2)
    (chargeR : ∀ i, ∑ j, a j * ‖R j (Y i)‖^2 ≤ ‖Y i‖^2) :
    ‖∑ i, a i • Y i‖ ^2 ≤ ∑ i, a i*‖Y i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  have H (i j : ι) :=
    mul_le_mul_of_nonneg_left (pair_bound L R Y hsL hsR hcomm hYl hYr i j) (mul_nonneg (ha i) (ha j))
  calc
    _ ≤ ∑ i, ∑ j, a i*a j*((‖L j (Y i)‖^2+‖R i (Y j)‖^2)/2) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      simpa only [mul_assoc,real_inner_comm (Y i) (Y j)] using H i j
    _ = ((∑ i, a i * ∑ j, a j*‖L j (Y i)‖^2) +
         (∑ j, a j * ∑ i, a i*‖R i (Y j)‖^2))/2 := by
      have HE : (∑ i, ∑ j, a i*(a j*‖R i (Y j)‖^2)) =
          ∑ i, ∑ j, a i*(a j*‖R j (Y i)‖^2) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
      rw [HE]
    _ ≤ _ := by
      have A := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset ι)) =>
        mul_le_mul_of_nonneg_left (chargeL i) (ha i))
      have B := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset ι)) =>
        mul_le_mul_of_nonneg_left (chargeR i) (ha i))
      linarith

theorem frame_bound (a : ι → ℝ) (ha : ∀ i, 0≤a i) (L R : ι → E →ₗ[ℝ] E)
    (hsL : ∀ i, Symm (L i)) (hsR : ∀ i, Symm (R i))
    (idemL : ∀ i x,L i (L i x)=L i x) (idemR : ∀ i x,R i (R i x)=R i x)
    (hcomm : ∀ i j x, L j (R i x)=R i (L j x))
    (chargeL : ∀ i y,L i y=y → ∑ j, a j * ‖L j y‖^2 ≤ ‖y‖^2)
    (chargeR : ∀ i y,R i y=y → ∑ j, a j * ‖R j y‖^2 ≤ ‖y‖^2) (X : E) :
    ∑ i, a i * ‖L i (R i X)‖^2 ≤ ‖X‖^2 := by
  classical
  let Y := fun i => L i (R i X)
  let S := ∑ i, a i * ‖Y i‖^2
  have hl (i : ι) : L i (Y i)=Y i := idemL i _
  have hr (i : ι) : R i (Y i)=Y i := by
    change R i (L i (R i X))=L i (R i X)
    rw [← hcomm,idemR]
  have Q : ‖∑ i, a i • Y i‖^2≤S :=
    synthesis_bound a ha L R Y hsL hsR hcomm hl hr (fun i=>chargeL i _ (hl i)) (fun i=>chargeR i _ (hr i))
  have C : ⟪X,∑ i,a i • Y i⟫=S := by
    rw [inner_sum]
    simp only [real_inner_smul_right]
    refine Finset.sum_congr rfl (fun i _ => congrArg (fun r : ℝ => a i*r) ?_)
    rw [← real_inner_self_eq_norm_sq]
    have HK (u v : E) : ⟪L i (R i u),v⟫=⟪u,L i (R i v)⟫ := by
      rw [hsL,hsR,← hcomm]
    have HH : L i (R i (Y i))=Y i := by rw [hr,hl]
    rw [show Y i=L i (R i X) by rfl, HK, HH]
  have F := real_inner_le_norm X (∑ i,a i • Y i)
  rw [C] at F
  have hS : 0≤S := Finset.sum_nonneg (fun i _=>mul_nonneg (ha i) (sq_nonneg _))
  change S≤‖X‖^2
  by_contra! h
  have hSpos : 0<S := (sq_nonneg ‖X‖).trans_lt h
  have V := mul_lt_mul_of_pos_right h hSpos
  have U := mul_le_mul_of_nonneg_left Q (sq_nonneg ‖X‖)
  have W := pow_le_pow_left₀ hS F 2
  rw [mul_pow] at W
  nlinarith only [V,U,W]

#print axioms frame_bound
end LocalRenyi
