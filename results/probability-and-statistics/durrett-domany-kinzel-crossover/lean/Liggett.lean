import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace DK
open Set Real
-- Konno, Theorem 7.4.1, second inequality gives both facts at the endpoint.
lemma holley_liggett {q : ℝ} (hq : 3/4 ≤ q) (hq1 : q < 1) (σ : ℝ → ℝ)
    (hl : ∀ p ∈ Icc (1/2:ℝ) 1, p ≤ q → 4*p*(1-p) ≤ q →
      (2*p-q+√(q*(q-4*p*(1-p))))/(2*p^2) ≤ σ p) :
    {p : ℝ | p ∈ Icc 0 q ∧ 0 < σ p}.Nonempty ∧
    sInf {p : ℝ | p ∈ Icc 0 q ∧ 0 < σ p} ≤ (1+√(1-q))/2 := by
  let z := (1+√(1-q))/2
  have e := Real.sq_sqrt (sub_nonneg.mpr hq1.le)
  have u : √(1-q) ≤ 1/2 := by nlinarith
  have l := Real.sqrt_nonneg (1-q)
  have hz : z ∈ Icc (1/2:ℝ) 1 := by unfold z; constructor <;> linarith
  have h0 : 0 < z := by linarith [hz.1]
  have hzq : z≤q := by unfold z; linarith
  have eq : 4*z*(1-z) = q := by unfold z; nlinarith
  have pos : 0 < σ z := by
    apply lt_of_lt_of_le _ (hl z hz hzq eq.le)
    exact div_pos (by linarith [hz.1,Real.sqrt_nonneg (q*(q-4*z*(1-z)))]) (by positivity)
  have mem : z ∈ {p : ℝ | p ∈ Icc 0 q ∧ 0 < σ p} :=
    ⟨⟨h0.le,by unfold z; linarith⟩,pos⟩
  exact ⟨⟨z,mem⟩,csInf_le ⟨0,fun _ h => h.1.1⟩ mem⟩
end DK
