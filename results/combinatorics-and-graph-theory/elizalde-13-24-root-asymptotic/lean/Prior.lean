import Lower
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Function Filter
open scoped Topology
namespace Elizalde
local instance (p:Prop):Decidable p:=Classical.propDecidable p

abbrev WeakPair (r:ℕ):={ab:Perm r×Perm r // InvIncluded ab.1 ab.2}
def Wcount (r:ℕ):ℕ:=Fintype.card (WeakPair r)

def rankWeakEquiv (r:ℕ):RankPair r≃WeakPair r where
  toFun ab:=⟨(ab.val.1,ab.val.2.trans Fin.revPerm),(goodRanks_inv _ _).mp ab.property⟩
  invFun ab:=⟨(ab.val.1,ab.val.2.trans Fin.revPerm),(goodRanks_inv _ _).mpr (by
    have he:(ab.val.2.trans Fin.revPerm).trans Fin.revPerm=ab.val.2:=by
      apply Equiv.ext; intro i; simp
    rw [he]
    exact ab.property)⟩
  left_inv ab:=by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (ab.val.2.trans Fin.revPerm).trans Fin.revPerm=ab.val.2
      apply Equiv.ext
      intro i
      simp
  right_inv ab:=by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (ab.val.2.trans Fin.revPerm).trans Fin.revPerm=ab.val.2
      apply Equiv.ext
      intro i
      simp

lemma Gcount_eq_Wcount (r:ℕ):Gcount r=Wcount r:=Fintype.card_congr (rankWeakEquiv r)

/-- Explicit classical/independent published weak-order rank estimate:
Boretsky et al, arXiv:2601.21158v1, Proposition 3.4 and the exact
factorial quotient in the proof of Proposition 3.1. Their inversion
sets use inverse permutations, equivalent by the inverse bijection
to the support convention in InvIncluded. Stirling converts
normalization by (r!)² into the raw count. This does not mention
adjacency, actual avoiders, or the Elizalde growth constant. -/
def WeakPrior : Prop :=
  ∃ C:ℝ,0≤C ∧ ∀ r:ℕ,0<r→
    |Real.log (Wcount r:ℝ)-(3/2)*(r:ℝ)*Real.log r|≤C*r


#print axioms Gcount_eq_Wcount
end Elizalde
