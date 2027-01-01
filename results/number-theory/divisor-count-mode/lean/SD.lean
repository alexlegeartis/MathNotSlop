import Weight
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section
open Filter Finset Set
open scoped BigOperators Topology
namespace DivisorMode

def lam (x:ℕ) : ℝ := Real.log (Real.log x)
-- Explicit arithmetic Dirichlet coefficient at s=1 and Euler product from
-- the pinned note, using the positive real logarithm of each local base.
def localFactor (L:ℂ→ℕ→ℂ) (p:Nat.Primes) (z:ℂ) : ℂ :=
  Complex.exp (z*(Real.log (1-1/(p.val:ℝ)):ℂ)) * (∑' e:ℕ,L z e/(p.val:ℂ)^e)
def limitFactor (L:ℂ→ℕ→ℂ) (z:ℂ) : ℂ := (∏' p:Nat.Primes,localFactor L p z)/Complex.Gamma z
abbrev A := limitFactor localA
abbrev F := limitFactor localF
abbrev B := fun z:ℂ=>A z-F z
abbrev C : ℝ := (F 1).re
abbrev c : ℝ := (deriv F 1/F 1).re

-- Classical Selberg theorem B, Harris--Subbarao (1985), p.401, (2.4)--(2.6),
-- equivalently written for an arbitrary multiplicative family with local
-- coefficients L_z(e), using the ordinary Dirichlet Euler products and
-- generalized binomial coefficients (1-u)^z. The residual coefficients b
-- are explicit, not unproved target-specific asymptotics. Weight n^-3/4 is
-- a stronger hypothesis than the source's (log(2n))^5/n for |z|≤2.
-- For the original theorem, write ζ(s)^z G(s,z)=∑g_z(n)n^-s on Re(s)>1,
-- G(s,z)=∑b_z(n)n^-s; this is the generic Euler factorization of local
-- coefficient products. Then G(1,z)/Γ(z) is limitFactor L z.
def SelbergPrior : Prop := ∀ (g:ℂ→ℕ→ℂ) (L:ℂ→ℕ→ℂ),
    (∀ z,g z 0=0 ∧ g z 1=1) →
    (∀ z m n,m.Coprime n→g z (m*n)=g z m*g z n) →
    (∀ z p e,p.Prime→g z (p^e)=L z e) →
    (∃ K:ℝ,0≤K ∧ ∀ z,‖z‖≤2→Summable (weight L z) ∧ (∑' n,weight L z n)≤K) →
    (∃ K:ℝ,0≤K ∧ ∀ x:ℕ,2≤x→∀ z:ℂ,‖z‖≤2→
      ‖(∑n∈index x,g z n)-(x:ℂ)*Complex.exp ((z-1)*(lam x:ℂ))*limitFactor L z‖≤
      K*(x:ℝ)*Real.exp ((z.re-2)*lam x))

-- The exact application to actual counting polynomials, with independently
-- proved weighted Euler-coefficient summability in Weight.
def HasSD (P:ℕ→Polynomial ℂ) (H:ℂ→ℂ) : Prop := ∃ K:ℝ,0≤K ∧ ∀ x:ℕ,2≤x→∀ z:ℂ,‖z‖≤2→
    ‖(P x).eval z-(x:ℂ)*Complex.exp ((z-1)*(lam x:ℂ))*H z‖≤K*(x:ℝ)*Real.exp ((z.re-2)*lam x)
lemma sdA (h:SelbergPrior) : HasSD polyA A:=by
  have H:=h a localA (fun z=>by simp [a,tau,val]) (fun z m n h=>a_mul z h) (fun z p e hp=>a_pp z hp) (weight_sum localA localA_zero localA_one (fun z hz e=>norm_localA hz e))
  simpa only [polyA_eval,HasSD] using H
lemma sdF (h:SelbergPrior) : HasSD polyF F:=by
  have H:=h f localF (fun z=>by simp [f,tau,val,powTwo]) (fun z m n h=>f_mul z h) (fun z p e hp=>f_pp z hp) (weight_sum localF localF_zero localF_one (fun z hz e=>norm_localF hz e))
  simpa only [polyF_eval,HasSD] using H
lemma sdB (h:SelbergPrior) : HasSD (fun x=>polyA x-polyF x) B:=by
  obtain ⟨K1,h1,H1⟩:=sdA h
  obtain ⟨K2,h2,H2⟩:=sdF h
  refine ⟨K1+K2,by positivity,?_⟩; intro x hx z hz
  rw [Polynomial.eval_sub]
  change ‖(polyA x).eval z-(polyF x).eval z-x*Complex.exp ((z-1)*(lam x:ℂ))*(A z-F z)‖≤_
  rw [show (polyA x).eval z-(polyF x).eval z-x*Complex.exp ((z-1)*(lam x:ℂ))*(A z-F z)=
    ((polyA x).eval z-x*Complex.exp ((z-1)*(lam x:ℂ))*A z)-((polyF x).eval z-x*Complex.exp ((z-1)*(lam x:ℂ))*F z) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add (H1 x hx z hz) (H2 x hx z hz)).trans_eq (by ring))

-- Entirety of normal convergent analytic families and logarithmic derivative
-- of an infinite product are standard complex analytic facts, not modal
-- estimates. The local Euler normal convergence is handled separately.
end DivisorMode
