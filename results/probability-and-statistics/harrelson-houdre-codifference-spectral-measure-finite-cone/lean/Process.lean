import Core
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finsupp.Basic
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

/-- Finite linear test of an actual real random field. -/
def linearTest {I : Type*} (t : I →₀ ℝ) (x : I → ℝ) : ℝ :=
  t.sum fun i a => a * x i

def characteristic {I : Type*} (P : Measure (I → ℝ)) (t : I →₀ ℝ) : ℂ :=
  ∫ x, Complex.exp ((linearTest t x : ℂ) * Complex.I) ∂P

def finiteChar {d : ℕ} (Q : Measure (Fin d → ℝ)) (t : Fin d → ℝ) : ℂ :=
  ∫ y, Complex.exp (((∑ i, t i * y i : ℝ) : ℂ)*Complex.I) ∂Q

/-- Genuine law, its normalized continuous characteristic exponent,
and infinite divisibility of every finite-dimensional marginal. The
root condition is the characteristic-function form of ID: roots are
the characteristic functions exp(ψ/N) of probability measures. -/
structure IDLaw (I : Type*) where
  law : Measure (I → ℝ)
  prob : IsProbabilityMeasure law
  psi : (I →₀ ℝ) → ℂ
  psi_zero : psi 0=0
  psi_cont : ∀ t, Continuous (fun r : ℝ => psi (r • t))
  char_eq : ∀ t, Complex.exp (psi t)=characteristic law t
  psi_neg : ∀ t, psi (-t)=conj (psi t)
  roots : ∀ (d : ℕ) (j : Fin d → I) (N : ℕ), 0<N →
    ∃ Q : Measure (Fin d → ℝ), IsProbabilityMeasure Q ∧
      ∀ t : Fin d → ℝ, finiteChar Q t =
        Complex.exp (psi (∑ i, Finsupp.single (j i) (t i)) / (N:ℂ))

def shiftTest (s : ℤ) (t : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  Finsupp.domCongr (Equiv.addRight s) t

/-- Strict stationarity on the actual two-sided sequence law and its
equivalent normalized exponent invariance. -/
def Stationary (P : IDLaw ℤ) : Prop :=
  (∀ s : ℤ, Measure.map (fun x : ℤ→ℝ => fun j => x (j+s)) P.law = P.law) ∧
  ∀ s t, P.psi (shiftTest s t)=P.psi t

/-- Independence of every two finite vectors at separation greater than m,
expressed by equality of the joint law to the product of its marginals. -/
def Dependent (m : ℕ) (P : IDLaw ℤ) : Prop :=
  ∀ (d e : ℕ) (j : Fin d → ℤ) (k : Fin e → ℤ),
    (∀ i l, (m:ℤ) < |j i-k l|) →
    Measure.map (fun x : ℤ→ℝ => ((fun i => x (j i)),(fun l => x (k l)))) P.law =
      (Measure.map (fun x : ℤ→ℝ => fun i => x (j i)) P.law).prod
      (Measure.map (fun x : ℤ→ℝ => fun l => x (k l)) P.law)

def Class (m : ℕ) (P : IDLaw ℤ) : Prop := Stationary P ∧ Dependent m P

/-- Actual codifference via the normalized exponent, including coincident indices. -/
def cod {I : Type*} (P : IDLaw I) (i j : I) : ℂ :=
  P.psi (Finsupp.single i 1 - Finsupp.single j 1) -
  P.psi (Finsupp.single i 1) - P.psi (-Finsupp.single j 1)

theorem shift_single (s j : ℤ) (a : ℝ) :
    shiftTest s (Finsupp.single j a)=Finsupp.single (j+s) a := by
  ext i
  simp [shiftTest, Finsupp.domCongr, Finsupp.single_apply, Equiv.addRight]

theorem cod_symm {I : Type*} (P : IDLaw I) (i j : I) :
    cod P j i=conj (cod P i j) := by
  unfold cod
  rw [map_sub,map_sub,←P.psi_neg,←P.psi_neg,←P.psi_neg]
  simp only [neg_sub,neg_neg]
  ring

theorem cod_shift (P : IDLaw ℤ) (hP : Stationary P) (s i j : ℤ) :
    cod P (i+s) (j+s)=cod P i j := by
  unfold cod
  rw [←shift_single,←shift_single]
  change P.psi ((Finsupp.domCongr (Equiv.addRight s)) (Finsupp.single i 1) -
      (Finsupp.domCongr (Equiv.addRight s)) (Finsupp.single j 1)) - _ - _ = _
  unfold shiftTest
  rw [←map_sub,←map_neg]
  exact congrArg₂ (·-·) (congrArg₂ (·-·) (hP.2 _ _) (hP.2 _ _)) (hP.2 _ _)

theorem cod_neg (P : IDLaw ℤ) (hP : Stationary P) (h : ℤ) :
    cod P 0 (-h)=conj (cod P 0 h) := by
  rw [←cod_shift P hP h 0 (-h)]
  simpa only [zero_add,neg_add_cancel] using cod_symm P 0 h

/-- test coefficients of the single generator at time r in the
finite moving-average of Eq. (2.2) of Harrelson–Houdré. -/
def localTest (m : ℕ) (t : ℤ →₀ ℝ) (r : ℤ) : Fin (m+1) →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun k => t (r+k.val))

def MAExp (m : ℕ) (P : IDLaw ℤ) (G : IDLaw (Fin (m+1))) : Prop :=
  ∀ (t : ℤ →₀ ℝ) (s : Finset ℤ),
    (∀ j ∈ t.support, ∀ k : Fin (m+1), j-(k.val:ℤ) ∈ s) →
      P.psi t=∑ r ∈ s, G.psi (localTest m t r)

/-- Exact established HH Th. 2.1 (2003 p854, Def.2.1/(2.2)),
    written in the normalized characteristic exponent formulation.
    The second clause is the converse construction from iid copies. -/
def HHPrior : Prop :=
  (∀ m (P : IDLaw ℤ), Class m P → ∃ G : IDLaw (Fin (m+1)), MAExp m P G) ∧
  (∀ m (G : IDLaw (Fin (m+1))), ∃ P : IDLaw ℤ, Class m P ∧ MAExp m P G)

theorem localTest_apply (m : ℕ) (t : ℤ →₀ ℝ) (r : ℤ) (k : Fin (m+1)) :
    localTest m t r k = t (r+k.val) := rfl

theorem localTest_sub (m : ℕ) (t u : ℤ →₀ ℝ) (r : ℤ) :
    localTest m (t-u) r = localTest m t r-localTest m u r := by
  ext k
  simp [localTest_apply]

theorem localTest_neg (m : ℕ) (t : ℤ →₀ ℝ) (r : ℤ) :
    localTest m (-t) r = -localTest m t r := by
  ext k
  simp [localTest_apply]

theorem localTest_single_some (m : ℕ) (j r : ℤ) (k : Fin (m+1))
    (hk : r+(k.val:ℤ)=j) (a : ℝ) :
    localTest m (Finsupp.single j a) r=Finsupp.single k a := by
  ext l
  simp only [localTest_apply, Finsupp.single_apply]
  have H : j=r+(l.val:ℤ) ↔ k=l := by
    constructor
    · intro h
      apply Fin.ext; omega
    · rintro rfl; exact hk.symm
  simp only [H]

theorem localTest_single_none (m : ℕ) (j r : ℤ)
    (hk : ∀ k : Fin (m+1), r+(k.val:ℤ)≠j) (a : ℝ) :
    localTest m (Finsupp.single j a) r=0 := by
  ext k
  simp [localTest_apply,Finsupp.single_apply,Ne.symm (hk k)]

end
end Codiff
