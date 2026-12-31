import Lens
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
open scoped BigOperators Topology
open Set Function
namespace FochiViola
noncomputable section

/-- The ordinary Euclidean S³, the unit quadratic sphere in ℝ⁴ in
its finite-product topology. No norm of the target space occurs here. -/
abbrev Sphere3 := {u : Fin 4→ℝ // ∑i,u i^2=1}

def antipode (u : Sphere3) : Sphere3 :=
  ⟨fun i=> -u.val i,by simpa using u.property⟩

/-- Borsuk–Ulam, precisely the usual dimension-three statement:
Matoušek, Using the Borsuk–Ulam Theorem (2003), Theorem 2.1.1,
(BU1a), p. 23 (n=3). This is the sole external typed premise. -/
def BorsukUlam3 : Prop :=
  ∀f : Sphere3→(Fin 3→ℝ),Continuous f→∃u : Sphere3,f u=f (antipode u)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every four independent directions determine a continuous odd map
from the ordinary sphere into the ambient normed space, never zero. -/
def direction (v : Fin 4→E) (u : Sphere3) : E := ∑i,u.val i • v i

theorem direction_antipode (v : Fin 4→E) (u : Sphere3) :
    direction v (antipode u)= -direction v u := by
  simp [direction,antipode,neg_smul,Finset.sum_neg_distrib]

theorem direction_continuous (v : Fin 4→E) : Continuous (direction v) := by
  unfold direction
  apply continuous_finsetSum
  intro i hi
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem direction_nonzero {v : Fin 4→E} (hv : LinearIndependent ℝ v) (u : Sphere3) :
    direction v u≠0 := by
  intro h
  have H := (Fintype.linearIndependent_iff.mp hv) u.val h
  have P := u.property
  simp [H] at P

/-- Condition (C') as stated in the original article, for every x,y
with strictly ordered norms. -/
def ConditionCPrime (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀x y : E, ‖x‖<‖y‖→∃z : E,
    ‖z‖=‖y‖ ∧ ‖(2:ℝ)•x-z‖=‖y‖ ∧
    ‖y+z‖=‖y+((2:ℝ)•x-z)‖ ∧ ‖y-z‖=‖y-((2:ℝ)•x-z)‖

/-- Source's original formulation (C), with two witnesses. -/
def ConditionC (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀x y : E,‖x‖<‖y‖→∃z w : E,
    (2:ℝ)•x=z+w ∧ ‖z‖=‖y‖ ∧ ‖w‖=‖y‖ ∧
      ‖y+z‖=‖y+w‖ ∧ ‖y-z‖=‖y-w‖

theorem conditions_equiv : ConditionC E↔ConditionCPrime E := by
  constructor
  · intro H x y h
    obtain ⟨z,w,he,hz,hw,hplus,hminus⟩:=H x y h
    have H' : (2:ℝ)•x-z=w := by rw [he]; abel
    exact ⟨z,hz,by rw [H']; exact hw,by rw [H']; exact hplus,by rw [H']; exact hminus⟩
  · intro H x y h
    obtain ⟨z,hz,hw,hplus,hminus⟩:=H x y h
    exact ⟨z,(2:ℝ)•x-z,by abel,hz,hw,hplus,hminus⟩

/-- Simultaneous triple of norm values along the boundary of the lens.
Borsuk–Ulam makes these equal at one antipodal pair. -/
def normTriple (x y : E) (v : E) : Fin 3→ℝ :=
  ![‖x+v‖,‖y+(x+v)‖,‖y-(x+v)‖]

omit [NormedSpace ℝ E] in
theorem normTriple_continuous (x y : E) : Continuous (normTriple x y) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_const.add continuous_id).norm
  · exact (continuous_const.add (continuous_const.add continuous_id)).norm
  · exact (continuous_const.sub (continuous_const.add continuous_id)).norm

/-- A direct symmetric-lens proof. Unlike the published note's first
argument, it works with the original (possibly non-strictly convex) norm
without an approximation or boundary-width regularity argument. -/
theorem equal_norm_of_four_independent (BU : BorsukUlam3)
    {v : Fin 4→E} (hv : LinearIndependent ℝ v) : ConditionCPrime E := by
  intro x y hxy
  let f : Sphere3→E := fun u=>radial x ‖y‖ (direction v u)
  have hc : Continuous f :=
    radial_comp_continuous x hxy (direction_continuous v) (direction_nonzero hv)
  have hOdd (u : Sphere3) : f (antipode u)= -f u := by
    simp [f,direction_antipode,radial_odd]
  obtain ⟨u,hu⟩:=BU (normTriple x y ∘ f) ((normTriple_continuous x y).comp hc)
  have H := radial_boundary x hxy (direction_nonzero hv u)
  change ‖x+f u‖≤‖y‖ ∧ ‖x-f u‖≤‖y‖ ∧ (‖x+f u‖=‖y‖ ∨ ‖x-f u‖=‖y‖) at H
  have h0 := congrFun hu (0:Fin 3)
  have h1 := congrFun hu (1:Fin 3)
  have h2 := congrFun hu (2:Fin 3)
  change ‖x+f u‖=‖x+f (antipode u)‖ at h0
  change ‖y+(x+f u)‖=‖y+(x+f (antipode u))‖ at h1
  change ‖y-(x+f u)‖=‖y-(x+f (antipode u))‖ at h2
  rw [hOdd,←sub_eq_add_neg] at h0 h1 h2
  have hA : ‖x+f u‖=‖y‖ := H.2.2.elim id (h0.trans)
  have hB : ‖x-f u‖=‖y‖ := h0.symm.trans hA
  have bridge : (2:ℝ)•x-(x+f u)=x-f u := by module
  exact ⟨x+f u,hA,by rw [bridge]; exact hB,by rw [bridge]; exact h1,by rw [bridge]; exact h2⟩

/-- All normed spaces of algebraic dimension at least four, including
infinite-dimensional spaces, with only the classical BU premise. -/
theorem equal_norm_dimension_ge_four (BU : BorsukUlam3) (hdim : (4:Cardinal)≤Module.rank ℝ E) :
    ConditionCPrime E := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank (n:=4) (by simpa using hdim)
  exact equal_norm_of_four_independent BU hv

theorem original_equal_norm_dimension_ge_four (BU : BorsukUlam3) (hdim : (4:Cardinal)≤Module.rank ℝ E) :
    ConditionC E := conditions_equiv.mpr (equal_norm_dimension_ge_four BU hdim)

end
end FochiViola
