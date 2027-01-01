import MvFunextLocal
import Genericity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Polynomial.Roots
open MeasureTheory MeasureTheory.Measure Set MvPolynomial
namespace Stevic.Putnam
variable {σ : Type} [Fintype σ]
lemma restrict_line (u x : σ → ℝ) (P : MvPolynomial σ ℝ) :
    ∃ q : Polynomial ℝ, ∀ t : ℝ, q.eval t = eval (u+t • x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun t => by simp⟩
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun t => by simp [hp,hq]⟩
  | mul_X P i hp =>
    obtain ⟨p,hp⟩ := hp
    exact ⟨p*(Polynomial.C (u i)+Polynomial.X*Polynomial.C (x i)),
      fun t => by simp [hp,Pi.add_apply,Pi.smul_apply]; exact Or.inl (mul_comm _ _)⟩

lemma line_null (P : MvPolynomial σ ℝ) (u : σ → ℝ) (hu : eval u P ≠ 0) :
    volume {x : σ → ℝ | eval x P = 0} = 0 := by
  have slice (x : σ → ℝ) : ∀ᵐ t : ℝ, eval (u+t • x) P ≠ 0 := by
    obtain ⟨q,hq⟩ := restrict_line u x P
    have q0 : q ≠ 0 := by
      intro e
      apply hu
      simpa [e] using (hq 0).symm
    rw [ae_iff]
    simp only [not_not,← hq]
    apply Set.Finite.measure_zero
    by_contra e
    apply q0
    exact q.eq_of_infinite_eval_eq 0 (by simpa using e)
  have hc : Continuous (fun z : (σ → ℝ) × ℝ => eval (u+z.2 • z.1) P) :=
    (continuous_poly P).comp (continuous_const.add (continuous_snd.smul continuous_fst))
  have sw : ∀ᵐ t : ℝ, ∀ᵐ x : σ → ℝ, eval (u+t • x) P ≠ 0 := by
    apply (Measure.ae_ae_comm (p:=fun x t => eval (u+t • x) P ≠ 0)
      (isOpen_ne_fun hc continuous_const).measurableSet).mp
    exact Filter.Eventually.of_forall slice
  obtain ⟨t,ht,hn⟩ := (sw.and (show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff])).exists
  have back : QuasiMeasurePreserving (fun x : σ → ℝ => t⁻¹ • (-u+x)) volume volume :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hn)).comp
      (quasiMeasurePreserving_add_left volume (-u))
  have done : ∀ᵐ x : σ → ℝ, eval x P ≠ 0 := by
    filter_upwards [back.ae ht] with x hx
    simpa [smul_inv_smul₀ hn] using hx
  simpa [ae_iff] using done
end Stevic.Putnam

namespace Stevic.Putnam
theorem poly_null : PolyNull := by
  intro σ inst P hP
  by_contra hn
  have he : ∃ u : σ→ℝ, eval u P≠0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext
    intro x
    simp [h x]
  obtain ⟨u,hu⟩ := he
  exact hn (line_null P u hu)
end Stevic.Putnam
