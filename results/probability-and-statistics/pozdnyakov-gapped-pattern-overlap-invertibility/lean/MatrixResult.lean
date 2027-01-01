import Solve
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped BigOperators
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A] [Fintype A]

/-- The actual square matrix indexed by every distinct source template. -/
def reducedMatrix {m:Model A} {r:Bool} (π:A→ℝ) (α:ℝ) :
    Matrix (Scenario m r) (Scenario m r) ℝ := overlapMatrix π α

theorem reduced_injective {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) {α:ℝ} (ha:0<α) (ha1:α≤1) :
    Function.Injective (reducedMatrix (m:=m) (r:=r) π α).mulVec := by
  intro x z hxz
  have ker:∀ i,∑ j, overlapMatrix π α i j*(x j-z j)=0 := by
    intro i
    have H := congrFun hxz i
    change (∑ j,overlapMatrix π α i j*x j)=(∑ j,overlapMatrix π α i j*z j) at H
    simp only [mul_sub,Finset.sum_sub_distrib,H,sub_self]
  funext i
  exact sub_eq_zero.mp (kernel_zero hp hone hr ha ha1 (fun j=>x j-z j) ker i)

/-- Actual invertibility in the matrix ring, not only an abstract kernel
condition or an existence proof for a single right-hand side. -/
theorem reduced_isUnit {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) {α:ℝ} (ha:0<α) (ha1:α≤1) :
    IsUnit (reducedMatrix (m:=m) (r:=r) π α) :=
  Matrix.mulVec_injective_iff_isUnit.mp (reduced_injective hp hone hr ha ha1)

theorem reduced_det_ne_zero {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) {α:ℝ} (ha:0<α) (ha1:α≤1) :
    (reducedMatrix (m:=m) (r:=r) π α).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (reduced_isUnit hp hone hr ha ha1)).ne_zero

theorem reduced_unique_solution {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A} {r:Bool}
    (hr:m.allowed r) {α:ℝ} (ha:0<α) (ha1:α≤1) (b:Scenario m r→ℝ) :
    ∃! y:Scenario m r→ℝ, ∀ i, ∑ j,overlapMatrix π α i j*y j=b i := by
  let M:=reducedMatrix (m:=m) (r:=r) π α
  have hi:Function.Injective M.mulVec := reduced_injective hp hone hr ha ha1
  have hs:Function.Surjective M.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr (reduced_isUnit hp hone hr ha ha1)
  obtain ⟨y,hy⟩:=hs b
  refine ⟨y,congrFun hy,?_⟩
  intro z hz
  apply hi
  exact (funext hz).trans hy.symm

end
end Poz
