import Obstruction
import Series
import Mathlib.Algebra.Polynomial.Eval.Defs
open Filter Topology Polynomial
open scoped BigOperators
namespace Synge
noncomputable section
/-- Membership of the rational-function field ℂ(z) at the origin. -/
def RA (f : ℂ → ℂ) : Prop :=
  ∃ (p q : ℂ[X]), q≠0 ∧ f =ᶠ[𝓝[≠] (0:ℂ)] (fun z => p.eval z/q.eval z)
/-- Differential algebraic relation as a finite polynomial in f,Df,...,D^rf,
    indexed by its exponent vectors; at least one coefficient germ is nonzero. -/
def DAlg (D : (ℂ → ℂ) → (ℂ → ℂ)) (K : (ℂ → ℂ) → Prop) (f : ℂ → ℂ) : Prop :=
  ∃ (r : ℕ) (s : Finset (Fin (r+1) → ℕ)) (a : (Fin (r+1) → ℕ) → ℂ → ℂ),
    (∀ e ∈ s,K (a e)) ∧ (∃ e∈s, ¬ a e =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0)) ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (∑ e ∈ s, a e z * ∏ i : Fin (r+1), ((D^[i.val]) f z)^(e i))=0
/-- Dreyfus–Hardouin–Roques, Prop. 2.6 additive direction, specialized to meromorphic
    germs at 0, σ(z)=4z, Euler derivation, K=∪ℂ(z,e^(iz/4^j)).
    The sign of f is immaterial (we use f−σf). -/
def DHRInput : Prop :=
  ∀ y b : ℂ → ℂ, MeromorphicAt y 0 → RF b →
    (fun z => y (4*z)-y z) =ᶠ[𝓝[≠] (0:ℂ)] b →
    DAlg DP RF y →
    ∃ (r : ℕ) (a : ℕ → ℂ), a r≠0 ∧
      ∃ (j : ℕ) (p q : Expr), (¬ ep j q =ᶠ[𝓝 (0:ℂ)] (fun _ => 0)) ∧
        DL a r b =ᶠ[𝓝[≠] (0:ℂ)] (fun z => rational j p q z-rational j p q (4*z))
/-- Standard differential field change of derivation (invertible factor z in K)
    and arithmetic closure of differential algebraicity under coefficients in K. -/
def ChangeDerivationInput : Prop :=
  ∀ f : ℂ → ℂ, MeromorphicAt f 0 → DAlg deriv RA f → DAlg DP RF f
def DAArithmeticInput : Prop :=
  ∀ f u v : ℂ → ℂ, MeromorphicAt f 0 → RF u → RF v → DAlg DP RF f →
    DAlg DP RF (fun z => u z*f z+v z)
theorem noDA_solution (DHR : DHRInput) (y : ℂ → ℂ) (hy : MeromorphicAt y 0)
    (he : (fun z => y (4*z)-y z) =ᶠ[𝓝[≠] (0:ℂ)] B) : ¬ DAlg DP RF y := by
  intro hDA
  obtain ⟨r,a,hr,j,p,q,hq,h⟩ := DHR y B hy rf_B he hDA
  exact no_coboundary r a hr j p q hq h
theorem noDA_V (DHR : DHRInput) : ¬ DAlg DP RF V :=
  noDA_solution DHR V V_analytic.meromorphicAt (V_shift.filter_mono nhdsWithin_le_nhds)
lemma rf_z_div_P : RF (fun z => z/P z) := RF0_RF (rf_div rf_id rf_P0 P_ne)
lemma rf_neg_zH : RF (fun z => -(z*H z)) :=
  RF0_RF (rf_neg (rf_mul rf_id (by simpa using rf_H 1)))
theorem noDA_Xgerm (DHR : DHRInput) (changeD : ChangeDerivationInput)
    (arith : DAArithmeticInput) : ¬ DAlg deriv RA Xgerm := by
  intro h
  let Y := fun z => (z/P z)*Xgerm z + (-(z*H z))
  have hY : AnalyticAt ℂ Y 0 := by
    exact (((analyticAt_id.div P_analytic P_ne).mul Xgerm_analytic).add
      ((analyticAt_id.mul H_analytic).neg))
  have hDA : DAlg DP RF Y := arith Xgerm _ _ Xgerm_analytic.meromorphicAt rf_z_div_P rf_neg_zH
    (changeD Xgerm Xgerm_analytic.meromorphicAt h)
  have he : Y =ᶠ[𝓝 (0:ℂ)] V := by
    filter_upwards [P_analytic.continuousAt.eventually_ne P_ne] with z hne
    unfold Y Xgerm V
    field_simp [hne]
    <;> ring
  have he4 := he.comp_tendsto (mul_tendsto 4)
  have HS : (fun z => Y (4*z)-Y z) =ᶠ[𝓝 (0:ℂ)] B := by
    filter_upwards [he4,he,V_shift] with z h1 h2 h3
    change Y (4*z)=V (4*z) at h1
    rw [h1,h2]
    exact h3
  exact noDA_solution DHR Y hY.meromorphicAt (HS.filter_mono nhdsWithin_le_nhds) hDA
end
end Synge
