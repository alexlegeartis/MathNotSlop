import ColorCharge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators RealInnerProductSpace
namespace LocalRenyi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem overlap_bound (a : ι → ℝ) (ha : ∀ i, 0≤a i) (hA : 0<∑ i,a i)
    (L R : ι → E →ₗ[ℝ] E)
    (hsL : ∀ i, Symm (L i)) (hsR : ∀ i, Symm (R i))
    (idemL : ∀ i x,L i (L i x)=L i x) (idemR : ∀ i x,R i (R i x)=R i x)
    (hcomm : ∀ i j x, L j (R i x)=R i (L j x))
    (chargeL : ∀ i y,L i y=y → ∑ j, a j * ‖L j y‖^2 ≤ ‖y‖^2)
    (chargeR : ∀ i y,R i y=y → ∑ j, a j * ‖R j y‖^2 ≤ ‖y‖^2)
    (X : E) (Y : ι→E) (hX : ‖X‖=1) (hY : ∀ i, ‖Y i‖=1)
    (hYL : ∀ i,L i (Y i)=Y i) (hYR : ∀ i,R i (Y i)=Y i) :
    ∃ i, 0<a i ∧ ⟪Y i,X⟫≤1/Real.sqrt (∑ i,a i) := by
  classical
  have B := frame_bound a ha L R hsL hsR idemL idemR hcomm chargeL chargeR X
  rw [hX,one_pow] at B
  have C : ∃ i, 0<a i ∧ ‖L i (R i X)‖^2≤1/(∑ i,a i) := by
    by_contra! h
    obtain ⟨i,hi⟩ : ∃ i, 0<a i := by
      by_contra! G
      exact hA.not_ge (Finset.sum_nonpos (fun j _ => G j))
    have Z (j : ι) : a j*(1/(∑ i,a i)) ≤ a j*‖L j (R j X)‖^2 := by
      rcases (ha j).eq_or_lt with h₀|hj
      · simp [← h₀]
      · exact mul_le_mul_of_nonneg_left (h _ hj).le (ha j)
    have Q := Finset.sum_lt_sum (fun j _=>Z j)
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i hi) hi⟩
    rw [← Finset.sum_mul] at Q
    have H : (∑ i,a i)*(1/(∑ i,a i))=1 := by field_simp
    rw [H] at Q
    exact (not_lt_of_ge B) Q
  obtain ⟨i,hi,hi'⟩ := C
  have T : ⟪Y i,X⟫=⟪Y i,L i (R i X)⟫ := by
    rw [← hsL,hYL,← hsR,hYR]
  refine ⟨i,hi,?_⟩
  rw [T]
  calc
    _ ≤ ‖Y i‖*‖L i (R i X)‖ := real_inner_le_norm .. 
    _ = ‖L i (R i X)‖ := by rw [hY,one_mul]
    _ ≤ 1/Real.sqrt (∑ i,a i) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      rwa [div_pow,Real.sq_sqrt hA.le, one_pow]

#print axioms overlap_bound
end LocalRenyi
