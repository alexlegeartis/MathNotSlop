import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Complex Real Polynomial Set Metric InnerProductSpace
namespace ErdosGap

def pc (p : Polynomial ℝ) : Polynomial ℂ := p.map Complex.ofRealHom

def t (p : Polynomial ℝ) (z : ℂ) : ℂ := (pc p).eval (Complex.cos z)

def Bound (p : Polynomial ℝ) (M : ℝ) : Prop :=
  ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |p.eval x| ≤ M

def Avoids (p : Polynomial ℝ) (r : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ < r → (pc p).eval z ≠ 0

def MarkovInput : Prop :=
  ∀ (p : Polynomial ℝ) (n : ℕ) (M : ℝ), p.natDegree ≤ n → Bound p M →
    Bound p.derivative ((n:ℝ)^2*M)

/-- The classical Bernstein-ellipse growth bound, equivalently Nevai–Erdélyi
Lemma 3.1 applied to the trigonometric polynomial p(cos z). No root restriction. -/
def GrowthInput : Prop :=
  ∀ (p : Polynomial ℝ) (n : ℕ) (M : ℝ), p.natDegree ≤ n → 0 ≤ M →
    Bound p M → ∀ z : ℂ, ‖t p z‖ ≤ M * Real.exp ((n:ℝ) * |z.im|)

/-- Trefethen, Approximation Theory and Approximation Practice (2013),
Theorem 8.2, equation (8.2), with ellipse parameter exp y. -/
def ChebApproxInput : Prop :=
  ∀ (p : Polynomial ℝ) (y M : ℝ), 0<y → 0≤M →
    (∀ z : ℂ, |z.im|≤y → ‖t p z‖≤M) → ∀ m:ℕ,
      ∃ q:Polynomial ℝ, q.natDegree≤m ∧
        Bound (p-q) (2*M*Real.exp (-(m:ℝ)*y)/(Real.exp y-1))

@[simp] lemma pc_eval_real (p : Polynomial ℝ) (x : ℝ) :
    (pc p).eval (x:ℂ) = ((p.eval x : ℝ):ℂ) := by
  rw [pc, Polynomial.eval_map]
  exact Polynomial.eval₂_hom (p := p) Complex.ofRealHom x

lemma analytic_t (p : Polynomial ℝ) (z : ℂ) : AnalyticAt ℂ (t p) z := by
  unfold t
  exact ((pc p).differentiable.comp Complex.differentiable_cos).analyticAt z

lemma t_conj (p : Polynomial ℝ) (z : ℂ) : t p (star z) = star (t p z) := by
  unfold t pc
  rw [show Complex.cos (star z) = star (Complex.cos z) from Complex.cos_conj z]
  simp only [Polynomial.eval_map]
  let g : ℂ →+* ℂ := Complex.conjAe.toRingHom
  change p.eval₂ Complex.ofRealHom (g (Complex.cos z)) = g (p.eval₂ Complex.ofRealHom (Complex.cos z))
  rw [Polynomial.hom_eval₂]
  have hg : g.comp Complex.ofRealHom = Complex.ofRealHom := by ext x; simp [g]
  rw [hg]

lemma t_norm_conj (p : Polynomial ℝ) (z : ℂ) : ‖t p (star z)‖ = ‖t p z‖ := by rw [t_conj]; simp

lemma t_norm_real (p : Polynomial ℝ) (M : ℝ) (h : Bound p M) (x : ℝ) :
    ‖t p (x:ℂ)‖ ≤ M := by
  rw [t,← Complex.ofReal_cos,pc_eval_real,Complex.norm_real,Real.norm_eq_abs]
  exact h _ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

abbrev center : ℂ := (Real.pi/2 : ℝ)

def R (r : ℝ) := r/4

def eta (r : ℝ) := r/16

def delta (r : ℝ) := (eta r)^2 / (60 * Real.log 5)

def z0 (r : ℝ) : ℂ := center + (eta r : ℂ)*Complex.I

lemma cos_small {r : ℝ} (hr : 0<r) (hr1 : r<1) {z : ℂ}
    (hz : ‖z-center‖ ≤ R r) : ‖Complex.cos z‖ < r := by
  let w := z-center
  have hw : ‖w‖ ≤ r/4 := hz
  have hw1 : ‖w‖ ≤ 1 := by linarith
  have hb := Complex.sin_bound hw1
  have ht := norm_add_le (Complex.sin w - (w-w^3/6)) (w-w^3/6)
  rw [sub_add_cancel] at ht
  have h2 := norm_sub_le w (w^3/6)
  rw [norm_div,norm_pow] at h2
  norm_num at h2
  have h3 : ‖w‖^3 ≤ ‖w‖ := by nlinarith [norm_nonneg w, mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw1)]
  have h5 : ‖w‖^5 ≤ ‖w‖ := by
    calc ‖w‖^5 = ‖w‖^3*‖w‖^2 := by ring
      _ ≤ ‖w‖^3*1 := by gcongr; nlinarith [norm_nonneg w]
      _ ≤ ‖w‖ := by simpa using h3
  have he : z=w+((Real.pi:ℂ)/2) := by simp [w,center]
  rw [he,Complex.cos_add_pi_div_two,norm_neg]
  linarith

lemma delta_range {r : ℝ} (hr : 0<r) (hr1 : r<1) : 0<delta r ∧ delta r<1 := by
  have he : 0<eta r := by unfold eta; linarith
  have he1 : eta r<1/16 := by unfold eta; linarith
  have hlog : 0<Real.log 5 := Real.log_pos (by norm_num)
  have hl : 1/2 ≤ Real.log 5 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : 0<(1/5:ℝ))
    rw [show (1/5:ℝ)=(5:ℝ)⁻¹ by norm_num,Real.log_inv] at H
    linarith
  unfold delta
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (eta r),mul_nonneg he.le (sub_nonneg.mpr he1.le)]
end ErdosGap
