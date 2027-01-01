import Sharp
import Sanity
import GradientEquality
import Integrability

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Haddad

-- The actual quantified original question, with all classical facts explicit.
theorem haddad_problem_two {n : ℕ} (hn : 2≤n)
    (had : HadamardBound n) (ball : BallVolume n) (lew : LewisChange n)
    (polar : PolarFormula n) (acl : NoFlatDirections n) (endpoint : Haddad28 n) :
    ∀ p : ℝ, 1≤p → ∀ (f : V n→ℝ) (g : V n→V n), Sobolev p f g → NZ f →
    0 < coefficient n p ∧
    SI g p ^ (-(1/(n:ℝ))) ≥ coefficient n p * GD volume g p ^ (1/((n:ℝ)*p)) := by
  intro p hp f g hf hnz
  exact original_answer had ball lew polar acl endpoint hn hp hf hnz

-- Sharp on actual ordinary C∞ compactly supported scalar functions for the two
-- ranges claimed in the pinned note. The p=1 result is classical.
theorem sharp_smooth_all_claimed_ranges {n : ℕ} (hn : 2≤n)
    (had : HadamardBound n) (ball : BallVolume n) (bf : BallFormula n)
    (lew : LewisChange n) (polar : PolarFormula n) (acl : NoFlatDirections n)
    (lip : LipSobolev n) (moll : MollifierSequence n)
    (sw : SmoothWeak n) (rz : RadialZonoidProduct n)
    (p : ℝ) (hp : p=1 ∨ 2≤p) (c : ℝ) (hc : coefficient n p<c) :
    ∃ (f : V n→ℝ) (g : V n→V n), Sobolev p f g ∧ NZ f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      SI g p ^ (-(1/(n:ℝ))) < c * GD volume g p ^ (1/((n:ℝ)*p)) := by
  rcases hp with he|h₂
  · subst p
    obtain ⟨f,g,hf,hz,hs,hcpt,hsharp⟩ := radial_endpoint_sharp sw rz polar acl hn
    exact ⟨f,g,hf,hz,hs,hcpt,hsharp c hc⟩
  · exact smooth_sharp had ball bf lew polar acl lip moll hn h₂ hc

end Haddad

#print axioms Haddad.haddad_problem_two
#print axioms Haddad.sharp_smooth_all_claimed_ranges
#print axioms Haddad.p2_equality
#print axioms Haddad.normalized_eq_iff
#print axioms Haddad.actual_gradient_equality_iff
#print axioms Haddad.tent_equality
#print axioms Haddad.radial_endpoint_sharp
#print axioms Haddad.smooth_sharp
#print axioms Haddad.bump_smooth
#print axioms Haddad.bump_compact
#print axioms Haddad.bump_nonzero
#print axioms Haddad.weak_test_detects
#print axioms Haddad.rep_D
#print axioms Haddad.second_moment
#print axioms Haddad.invariance
#print axioms Haddad.SI_tent_tendsto
#print axioms Haddad.GD_tendsto
#print axioms Haddad.GD_integrable
#print axioms Haddad.genuine_integrals
