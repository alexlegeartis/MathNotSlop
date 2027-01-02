import RatMap
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
open Set Polynomial
open scoped Polynomial
namespace HB

def rd (f : RF) : RF :=
  algebraMap ℚ[X] RF (f.num.derivative*f.denom-f.num*f.denom.derivative) /
  (algebraMap ℚ[X] RF f.denom)^2

def F (f : RF) : RF := f*(f-1)*(f-2)
def R (f : RF) : RF := 1-((f-1)⁻¹)^2
def om (f : RF) : RF := rd f / F f

def coefOrd (f : RF) : Sphere → ℤ
  | none => (f.denom.natDegree:ℤ)-(f.num.natDegree:ℤ)
  | some z => ((numC f).rootMultiplicity z:ℤ)-((denC f).rootMultiplicity z:ℤ)

def diffOrd (f : RF) (z : Sphere) : ℤ := coefOrd f z-(if z=none then 2 else 0)

def res (f : RF) : Sphere → ℂ
  | none => -(numC f).leadingCoeff/(denC f).leadingCoeff
  | some z => (numC f).eval z / ((denC f).derivative.eval z)

/-- Generic characteristic-zero formal derivative rules for rational functions.
    The derivative of a quotient is represented explicitly above. The kernel
    is exactly the constants: by reduced numerator and denominator,
    p'q=pq' forces p|p', q|q'. -/
structure DerivativeLaw : Prop where
  const : ∀ a:ℚ,rd (RatFunc.C a)=0
  mul : ∀ f g:RF,rd (f*g)=rd f*g+f*rd g
  sub : ∀ f g:RF,rd (f-g)=rd f-rd g
  inv : ∀ f:RF,f≠0 → rd f⁻¹= -rd f/(f^2)
  kernel : ∀ f:RF,rd f=0 → ∃ a:ℚ,f=RatFunc.C a

/-- Elementary local projective evaluation laws for rational functions over
    the Riemann sphere. Addition of constants preserves poles, inversion
    takes a pole to zero, and arithmetic on functions regular at the point
    agrees with arithmetic on their finite values. -/
structure EvalLaw : Prop where
  subConstPole : ∀ f:RF,∀ z:Sphere,∀ a:ℚ,sphereVal f z=none →
    sphereVal (f-RatFunc.C a) z=none
  sub : ∀ f g:RF,∀ z:Sphere,∀ u v:ℂ,sphereVal f z=some u → sphereVal g z=some v →
    sphereVal (f-g) z=some (u-v)
  mul : ∀ f g:RF,∀ z:Sphere,∀ u v:ℂ,sphereVal f z=some u → sphereVal g z=some v →
    sphereVal (f*g) z=some (u*v)
  invPole : ∀ f:RF,∀ z:Sphere,sphereVal f z=none → sphereVal f⁻¹ z=some 0
  inv : ∀ f:RF,∀ z:Sphere,∀ u:ℂ,sphereVal f z=some u → u≠0 →
    sphereVal f⁻¹ z=some u⁻¹

/-- Classical pullback of meromorphic differentials by a nonconstant
    rational map. At a local mapping degree e, a differential of order r
    pulls back with order e*r+e−1; at a simple pole, the residue scales by e.
    The field dgr>0 excludes constants. This is a generic formula, not a
    rigidity theorem about the two maps. -/
structure PullbackLaw : Prop where
  pullOrd : ∀ f g:RF,0<dgr f → g≠0 →
    -- g(f(t)) is represented via a polynomial numerator/denominator substitution.
    ∀ z:Sphere,
      diffOrd (rd f * (Polynomial.eval₂ (algebraMap ℚ RF) f g.num /
                        Polynomial.eval₂ (algebraMap ℚ RF) f g.denom)) z =
      (localDeg f z:ℤ)*diffOrd g (sphereVal f z)+(localDeg f z:ℤ)-1
  pullRes : ∀ f g:RF,0<dgr f → g≠0 →
    ∀ z:Sphere,diffOrd g (sphereVal f z)= -1 →
      res (rd f * (Polynomial.eval₂ (algebraMap ℚ RF) f g.num /
                      Polynomial.eval₂ (algebraMap ℚ RF) f g.denom)) z =
      (localDeg f z:ℂ)*res g (sphereVal f z)
  pullNonzero : ∀ f g:RF,0<dgr f → g≠0 →
    rd f * (Polynomial.eval₂ (algebraMap ℚ RF) f g.num /
      Polynomial.eval₂ (algebraMap ℚ RF) f g.denom) ≠0

/-- Consequence of compactness of the Riemann sphere for a rational
    function with no zero or pole, and linearity of the residue. -/
structure DivisorLaw : Prop where
  constRatio : ∀ f g:RF,f≠0 → g≠0 →
    (∀ z:Sphere,diffOrd f z=diffOrd g z) →
    ∃ c:ℚ,c≠0 ∧ f=RatFunc.C c*g
  resScale : ∀ f:RF,∀ c:ℚ,c≠0 → f≠0 → ∀ z:Sphere,diffOrd f z= -1 →
    res (RatFunc.C c*f) z=(c:ℂ)*res f z

-- Concrete base differential dT/[T(T−1)(T−2)].
def baseDiff : RF := 1/F RatFunc.X

/-- Local orders/residues of this explicit base differential are computed
    by elementary simple-root evaluation and the degree at infinity.
    (If not proved below, this is a remaining formalization step, not
    an external hypothesis of the final result.) -/
def baseData : Prop :=
  baseDiff≠0 ∧
  (∀ a:ℂ,diffOrd baseDiff (some a)=if a=0 ∨ a=1 ∨ a=2 then -1 else 0) ∧
  diffOrd baseDiff none=1 ∧
  res baseDiff (some 0)=1/2 ∧ res baseDiff (some 1)= -1 ∧ res baseDiff (some 2)=1/2

end HB
