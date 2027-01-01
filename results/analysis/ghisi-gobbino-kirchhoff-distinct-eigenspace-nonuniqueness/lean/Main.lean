import Semantics
open Set
namespace Kirchhoff
noncomputable section

/-- Conditions (2.3)–(2.4) in the strict case, using the explicit
modulus ω(s)=s^α, weight φ(s)=1+s and Λ=1. -/
def SourceAdmissible (m:ℝ→ℝ) (C alpha:ℝ) : Prop :=
  Continuous m ∧ (∀ s:ℝ,0≤s→1≤m s) ∧ 0<C ∧ Holder m C alpha ∧
  ContinuousOn (fun s:ℝ=>s^alpha) (Ici 0) ∧ (0:ℝ)^alpha=0 ∧
  (∀ s:ℝ,0≤s→0≤s^alpha) ∧ MonotoneOn (fun s:ℝ=>s^alpha) (Ici 0) ∧
  (∀ s t:ℝ,0≤s→0≤t→(s+t)^alpha≤s^alpha+t^alpha) ∧
  (∀ s:ℝ,0<s→s*(1/s)^alpha≤1+s) ∧ (∀ s:ℝ,0≤s→1≤1+s)

theorem source_admissible {n:ℕ} {lam a b:Vec n} (W:Nonunique lam a b)
    {C alpha:ℝ} (hC:0<C) (h:Holder W.m C alpha) (ha:0<alpha) (ha1:alpha≤1) :
    SourceAdmissible W.m C alpha :=
  ⟨W.cont,fun s _=>(W.bounds s).1,hC,h,source_modulus alpha ha ha1⟩

/-- Ghisi–Gobbino (2008), Open Problem 4.1 (reposed as 2009 OP4): a counterexample in R²,
with the exact positive self-adjoint operator, actual analytic branches,
all remaining source hypotheses and the two different initial eigenspaces. -/
theorem open_problem4 (H:PolynomialIVP) :
    ∃ (W:Nonunique lam2 a2 b2) (C:ℝ), SourceAdmissible W.m C (1/3) ∧
      ActualWitness W ∧ ActualDegenerate lam2 a2 b2 W.m ∧
      ActualEigen lam2 a2 4 ∧ ActualEigen lam2 b2 1 ∧
      ¬∃ e,ActualEigen lam2 a2 e ∧ ActualEigen lam2 b2 e := by
  obtain ⟨W,C,hC,h,hl,ha,hb,hno,hd⟩:=counterexample2 H
  have hp : ∀ i,0≤lam2 i:=fun i=>(hl i).le
  refine ⟨W,C,source_admissible W hC h (by norm_num) (by norm_num),
    actual_witness hp W,actual_degenerate hp hd,(actual_eig_iff _ _ _).mpr ha,
    (actual_eig_iff _ _ _).mpr hb,?_⟩
  intro E
  obtain ⟨e,he,hf⟩:=E
  exact hno ⟨e,(actual_eig_iff _ _ _).mp he,(actual_eig_iff _ _ _).mp hf⟩

/-- The full strengthened assertion in R⁴, for every positive exponent
strictly below one, with neither initial vector an eigenvector. -/
theorem arbitrary_subunit (H:PolynomialIVP) (alpha:ℝ) (ha:0<alpha) (ha1:alpha<1) :
    ∃ (W:Nonunique lam4 a4 b4) (C:ℝ), SourceAdmissible W.m C alpha ∧
      ActualWitness W ∧ ActualDegenerate lam4 a4 b4 W.m ∧
      (∀ e,¬ActualEigen lam4 a4 e) ∧ (∀ e,¬ActualEigen lam4 b4 e) := by
  obtain ⟨W,C,hC,h,hl,han,hbn,hd⟩:=counterexample4 H alpha ha ha1
  have hp : ∀ i,0≤lam4 i:=fun i=>(hl i).le
  refine ⟨W,C,source_admissible W hC h ha ha1.le,actual_witness hp W,actual_degenerate hp hd,
    ?_,?_⟩
  · intro e E; exact han e ((actual_eig_iff _ _ _).mp E)
  · intro e E; exact hbn e ((actual_eig_iff _ _ _).mp E)
end
end Kirchhoff

#print axioms Kirchhoff.open_problem4
#print axioms Kirchhoff.arbitrary_subunit
#print axioms Kirchhoff.counterexample2
#print axioms Kirchhoff.counterexample4
#print axioms Kirchhoff.departure
#print axioms Kirchhoff.energy_depart
#print axioms Departure.reconstruct
#print axioms Kirchhoff.actual_witness
#print axioms Kirchhoff.actual_degenerate
#print axioms Kirchhoff.gevrey_norm_sq
#print axioms Kirchhoff.branch_gevrey
#print axioms Kirchhoff.half_sq
#print axioms Kirchhoff.source_admissible
