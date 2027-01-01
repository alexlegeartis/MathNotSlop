import Bergman
import PartResult
open Set Filter Topology Complex MeasureTheory InnerProductSpace
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
def Toeplitz (hb:BergmanClosedInput) (s:Symbol) : Bergman→L[ℂ] Bergman :=
  toeplitz hb (symD s) (sym_harmonic s).continuousOn (sym_bound s)
def comm (hb:BergmanClosedInput) (s t:Symbol) : Bergman→L[ℂ] Bergman :=
  (Toeplitz hb s).comp (Toeplitz hb t)-(Toeplitz hb t).comp (Toeplitz hb s)
/-- Stroethoff 1993, Theorem 1(a) iff (b), 1997 Theorem 4.10(a) iff (b),
restricted to the actual bounded harmonic symbols that have two bounded
analytic pieces. The Toeplitz map above is the genuine orthogonal projection
of pointwise multiplication in normalized L²(D). -/
def EssentialInput (P:HoffmanInput) (hb:BergmanClosedInput) : Prop :=
  ∀ s t:Symbol, IsCompactOperator (comm hb s t : Bergman→Bergman) ↔
    ∀ m:M, Corona m → Mode (pairPull P m s) (pairPull P m t)
lemma concrete_symbols (s:Sites) (z:ℂ) (hz:z∈D) :
    symD s.F z=atom s.a z+conj (atom s.b z)+atom s.c z+conj (atom s.c z) ∧
    symD s.G z=(atom s.a z)^2+conj ((atom s.b z)^2)+atom s.c z+conj (atom s.c z) := by
  change symD s.F (⟨z,hz⟩:Disk).val=_ ∧ symD s.G (⟨z,hz⟩:Disk).val=_
  rw [sym_ev,sym_ev,Sites.F,Sites.G,fSym_val,gSym_val]
  simp [Sites.ha,Sites.hb,Sites.hc]
/-- Full stated construction for any three chosen distinct boundary points,
with exact external classical inputs, not assumed local behavior. -/
theorem three_modes (C:CoronaInput) (P:HoffmanInput) (hb:BergmanClosedInput) (T:EssentialInput P hb)
    (s:Sites) :
    HarmonicOnNhd (symD s.F) D ∧ HarmonicOnNhd (symD s.G) D ∧
    (∃ B:ℝ,∀ z∈D, ‖symD s.F z‖≤B) ∧ (∃ B:ℝ,∀ z∈D, ‖symD s.G z‖≤B) ∧
    IsCompactOperator (comm hb s.F s.G : Bergman→Bergman) ∧
    ∃ m1 m2 m3:M,
      m1 Z=s.a ∧ m2 Z=s.b ∧ m3 Z=s.c ∧
      Corona m1 ∧ Corona m2 ∧ Corona m3 ∧
      (part m1).Nontrivial ∧ (part m2).Nontrivial ∧ (part m3).Nontrivial ∧
      part m1≠part m2 ∧ part m1≠part m3 ∧ part m2≠part m3 ∧
      E1 (pairPull P m1 s.F) (pairPull P m1 s.G) ∧
      E2 (pairPull P m2 s.F) (pairPull P m2 s.G) ∧
      E3 (pairPull P m3 s.F) (pairPull P m3 s.G) :=
  ⟨sym_harmonic _,sym_harmonic _,sym_bound _,sym_bound _,
    (T _ _).2 (every_part C P s),special_parts C P s⟩
end Stroethoff
