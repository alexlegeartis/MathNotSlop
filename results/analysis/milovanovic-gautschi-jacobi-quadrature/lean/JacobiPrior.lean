import Jacobi
open MeasureTheory Set Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

/-- DLMF §18.2(vi) and Table 18.3.1: simple interior roots and degree n.
Factorization is the exact product of those roots, with nonzero leading coefficient. -/
structure JacobiRoots (A B : ℝ) (n : ℕ) where
  roots : Finset ℝ
  card : roots.card=n
  interior : ∀ x∈roots, x∈Ioo (0:ℝ) 1
  c : ℝ
  c_ne : c≠0
  factor : shifted A B n=C c * rp roots

/-- The remaining four external inputs are classical Jacobi results only,
with their exact polynomial, measure and parameter hypotheses. No tilted
quadrature conclusion, combined-node sign or sharpness statement is an input. -/
structure ClassicalJacobi : Prop where
  roots : ∀ (A B : ℝ) (n : ℕ), 0<A → 0<B → Nonempty (JacobiRoots A B n)
  gauss : ∀ (A B : ℝ) (n : ℕ), 0<A → 0<B → 1≤n →
    ∀ R : JacobiRoots A B n, Nonempty (Gauss (mu A B) R.roots)
  /-- DLMF 18.9.15, under t=(1-x)/2. -/
  derivative_eq : ∀ (A B : ℝ) (n : ℕ), 0<A → 0<B → 1≤n →
    (shifted A B n).derivative=C (-((n:ℝ)+A+B-1))*shifted (A+1) (B+1) (n-1)
  /-- DLMF 18.8.1 first row, under the same change of coordinate. -/
  ode_eq : ∀ (A B : ℝ) (n : ℕ), 0<A → 0<B → ∀ x : ℝ,
    h x * (shifted A B n).derivative.derivative.eval x +
    (A-(A+B)*x) * (shifted A B n).derivative.eval x +
    (n:ℝ)*((n:ℝ)+A+B-1)*(shifted A B n).eval x=0

lemma normalized_derivative (H : ClassicalJacobi) {A B : ℝ} {n : ℕ}
    (ha : 0<A) (hb : 0<B) (hn : 1≤n)
    (P : JacobiRoots A B n) (Q : JacobiRoots (A+1) (B+1) (n-1)) :
    (rp P.roots).derivative = C (n:ℝ)*rp Q.roots := by
  have E := H.derivative_eq A B n ha hb hn
  rw [P.factor,Q.factor,derivative_C_mul,← mul_assoc,← C_mul] at E
  have he : P.c*(n:ℝ)= -((n:ℝ)+A+B-1)*Q.c := by
    have H' := congrArg Polynomial.leadingCoeff E
    simpa only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_derivative,
      (rp_monic P.roots).leadingCoeff,(rp_monic Q.roots).leadingCoeff,
      rp_deg,P.card,one_mul,mul_one] using H'
  rw [← he,C_mul,mul_assoc] at E
  exact mul_left_cancel₀ (C_ne_zero.mpr P.c_ne) E

lemma normalized_ode (H : ClassicalJacobi) {A B : ℝ} {n : ℕ}
    (ha : 0<A) (hb : 0<B) (P : JacobiRoots A B n) (x : ℝ) :
    h x * (rp P.roots).derivative.derivative.eval x +
    (A-(A+B)*x) * (rp P.roots).derivative.eval x +
    (n:ℝ)*((n:ℝ)+A+B-1)*(rp P.roots).eval x=0 := by
  have E := H.ode_eq A B n ha hb x
  rw [P.factor,derivative_C_mul,derivative_C_mul] at E
  simp only [eval_mul,eval_C] at E
  have HH : P.c*(h x * (rp P.roots).derivative.derivative.eval x +
    (A-(A+B)*x) * (rp P.roots).derivative.eval x +
    (n:ℝ)*((n:ℝ)+A+B-1)*(rp P.roots).eval x)=0 := by
    linear_combination E
  exact (mul_eq_zero.mp HH).resolve_left P.c_ne

theorem jacobi_facts (H : ClassicalJacobi) : JacobiFacts := by
  constructor
  intro A B n ha hb hn
  obtain ⟨P⟩ := H.roots A B n ha hb
  obtain ⟨Q⟩ := H.roots (A+1) (B+1) (n-1) (by linarith) (by linarith)
  obtain ⟨G⟩ := H.gauss A B n ha hb hn P
  have hD := normalized_derivative H ha hb hn P Q
  have hdis : Disjoint P.roots Q.roots := by
    apply Finset.disjoint_left.mpr
    intro x hP hQ
    have H' := derivative_rp_at hP
    rw [hD,eval_mul,eval_C,(rp_eval_zero_iff _ _).mpr hQ,mul_zero] at H'
    exact (cardP_at_ne P.roots x) H'.symm
  -- The case n=1 needs no zero-node Gaussian rule.
  let GQ : 2≤n → Gauss (mu (A+1) (B+1)) Q.roots := fun hn' =>
    Classical.choice (H.gauss (A+1) (B+1) (n-1) (by linarith) (by linarith) (by omega) Q)
  exact ⟨⟨P.roots,Q.roots,P.card,Q.card,hdis,P.interior,Q.interior,
    ⟨P.c,P.c_ne,P.factor⟩,⟨Q.c,Q.c_ne,Q.factor⟩,
    hD,normalized_ode H ha hb P,G,GQ⟩⟩
end
end JacobiQuad
