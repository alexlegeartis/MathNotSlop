import Glue
import Normalize
namespace Pales
open Set
/-- Páles's 2001 Problem 4, with the stronger quantitative residual bound as in later note #862.
The inputs are established independent theorems, not axioms. -/
theorem answer_strong (M : MrowiecInput) (N : NgInput) (P : ApproxInput)
    {I : Set ℝ} (hI : IsOpen I) (hC : Convex ℝ I)
    {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) {f : ℝ → ℝ}
    (H : Wright I ε δ f) :
    ∃ (A : ℝ →+ ℝ), ApproxConv I (4*ε) (4*δ) (fun x => f x-A x) ∧
      ∃ (g h l : ℝ → ℝ), ConvexOn ℝ I g ∧
        (∀ x ∈ I, |h x| ≤ 2*δ) ∧ LipschitzBound I (4*ε) l ∧
        ∀ x ∈ I, f x = A x+g x+h x+l x := by
  rcases I.eq_empty_or_nonempty with hE|hNE
  · subst I
    refine ⟨0,?_,0,0,0,?_,?_,?_,?_⟩
    · simp [ApproxConv]
    · exact ⟨convex_empty,by simp⟩
    · simp
    · simp [LipschitzBound]
    · simp
  obtain ⟨A,hB,hW⟩ := global_residual M N hI hC hNE H he hd
  have ha := approx_convex hC hW hB he hd
  obtain ⟨g,h,l,hg,hh,hl,hEq⟩ := P I hI hC hNE _ _ (by linarith) (by linarith) _ ha
  refine ⟨A,ha,g,h,l,hg,?_,hl,?_⟩
  · intro x hx
    linarith [hh x hx]
  · intro x hx
    have H := hEq x hx
    linarith
/-- Original scope and bound of note #600, by weakening the sharper estimate. -/
theorem answer (M : MrowiecInput) (N : NgInput) (P : ApproxInput)
    {I : Set ℝ} (hI : IsOpen I) (hC : Convex ℝ I)
    {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) {f : ℝ → ℝ}
    (H : Wright I ε δ f) :
    ∃ (A : ℝ →+ ℝ), ApproxConv I (8*ε) (4*δ) (fun x => f x-A x) ∧
      ∃ (g h l : ℝ → ℝ), ConvexOn ℝ I g ∧
        (∀ x ∈ I, |h x| ≤ 2*δ) ∧ LipschitzBound I (8*ε) l ∧
        ∀ x ∈ I, f x = A x+g x+h x+l x := by
  obtain ⟨A,hA,g,h,l,hg,hh,hl,hEq⟩ := answer_strong M N P hI hC he hd H
  refine ⟨A,?_,g,h,l,hg,hh,?_,hEq⟩
  · intro x hx y hy t ht
    have H := hA x hx y hy t ht
    have hP := mul_nonneg (mul_nonneg (mul_nonneg he ht.1) (sub_nonneg.mpr ht.2)) (abs_nonneg (x-y))
    linarith only [H,hP]
  · intro x hx y hy
    exact (hl x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (x-y)))
end Pales
#print axioms Pales.answer
#print axioms Pales.answer_strong
#print axioms Pales.global_residual
#print axioms Pales.approx_convex
#print axioms Pales.rotation_step
#print axioms Pales.segment_bound
