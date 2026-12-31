import Distribution
import Barycenter
import Noncongruence
open scoped BigOperators Real InnerProductSpace ENNReal NNReal Topology
open Set Function MeasureTheory Filter Bornology
namespace Bacher
noncomputable section

theorem pattern_volume_pos (m k : ℕ) (b : Mask (k+1)) :
    0<volume (patternBody m k b) := by
  have H := (pattern_polytope m k b).2.2.1
  exact (isOpen_interior.measure_pos volume H).trans_le (measure_mono interior_subset)

theorem pattern_volume_finite (m k : ℕ) (b : Mask (k+1)) :
    volume (patternBody m k b)≠∞ :=
  (patternBody_compact m k b).measure_lt_top.ne

theorem pattern_injective (m k : ℕ) : Injective (patternBody m k) := by
  intro b c h
  by_contra hn
  have H := pattern_rigid_noncongruent b c hn (LinearIsometryEquiv.refl ℝ (Space m)) 0
  apply H
  simpa using h

theorem pattern_card (k : ℕ) : Fintype.card (Mask (k+1))=2^(k+1) := by
  simp [Mask]

/-- Every prescribed size, every dimension d=m+2: actual compact convex
polytopes with volume centroid zero, pairwise noncongruent, identical
radial distributions and all degree-wise spectral pairings of locally
bounded Borel transforms. The only external mathematical input here is
rotation invariance of homogeneous harmonic polynomial restrictions;
the projections use any classical finite orthonormal degree basis. -/
theorem bacher_full (m M : ℕ) :
    ∃k : ℕ,M≤Fintype.card (Mask (k+1)) ∧
    (∀b : Mask (k+1),Polytope (patternBody m k b) ∧
      0<volume (patternBody m k b) ∧ volume (patternBody m k b)≠∞ ∧
      centroid (patternBody m k b)=0) ∧
    (∀b c : Mask (k+1),b≠c→∀(L : Space m≃ₗᵢ[ℝ]Space m) (a : Space m),
      (fun x=>L x+a) '' patternBody m k b≠patternBody m k c) ∧
    (∀b c : Mask (k+1),radialDist m k b=radialDist m k c) ∧
    (∀l : ℕ,(HarmonicInvariant m l)→∀B : HarmonicBasis m l,
      ∀b c : Mask (k+1),
        harmonicNorm B (patternRadialBB m k b)=harmonicNorm B (patternRadialBB m k c) ∧
        ∀(ψ χ : ℝ→ℝ) (hm : Measurable ψ) (hn : Measurable χ)
          (hp : LocallyBounded ψ) (hq : LocallyBounded χ),
        harmonicForm B (patternTransform m k b ψ hm hp) (patternTransform m k b χ hn hq)=
        harmonicForm B (patternTransform m k c ψ hm hp) (patternTransform m k c χ hn hq)) := by
  refine ⟨M,?_,fun b=>⟨pattern_polytope m M b,pattern_volume_pos m M b,pattern_volume_finite m M b,pattern_centroid_zero m M b⟩,
    fun b c hbc=>pattern_rigid_noncongruent b c hbc,pattern_distribution m M,?_⟩
  · rw [pattern_card]; exact Nat.le_of_lt (Nat.lt_two_pow_self (n:=M+1) |>.trans_le (le_refl _)) |> (Nat.le_succ M).trans
  · intro l H B b c
    exact ⟨pattern_radial_norm m M l B H b c,pattern_harmonic_cross m M l B H b c⟩

/-- A direct binary version of Bacher's existence question in every
Euclidean dimension at least two, with known classical degree basis
and invariance as typed inputs. -/
theorem bacher_original (m : ℕ)
    (basis : ∀l : ℕ,HarmonicBasis m l) (invariant : ∀l : ℕ,HarmonicInvariant m l) :
    ∃k : ℕ,∃b c : Mask (k+1),Polytope (patternBody m k b) ∧ Polytope (patternBody m k c) ∧
      centroid (patternBody m k b)=0 ∧ centroid (patternBody m k c)=0 ∧
      (∀(L : Space m≃ₗᵢ[ℝ]Space m) (a : Space m),(fun x=>L x+a) '' patternBody m k b≠patternBody m k c) ∧
      ∀l : ℕ,harmonicNorm (basis l) (patternRadialBB m k b)=harmonicNorm (basis l) (patternRadialBB m k c) := by
  let b : Mask (0+1) := fun _=>false
  let c : Mask (0+1) := fun _=>true
  have hbc : b≠c := by
    intro h
    have H := congrFun h (0 : Fin (0+1))
    simp [b,c] at H
  exact ⟨0,b,c,pattern_polytope m 0 b,pattern_polytope m 0 c,
    pattern_centroid_zero m 0 b,pattern_centroid_zero m 0 c,pattern_rigid_noncongruent b c hbc,
    fun l=>pattern_radial_norm m 0 l (basis l) (invariant l) b c⟩

end
end Bacher

#print axioms Bacher.bacher_original
#print axioms Bacher.bacher_full
#print axioms Bacher.pattern_distribution
#print axioms Bacher.pattern_harmonic_cross
#print axioms Bacher.pattern_rigid_noncongruent
#print axioms Bacher.pattern_centroid_zero
#print axioms Bacher.surface_rotate
#print axioms Bacher.proj_commute
#print axioms Bacher.proj_pair
#print axioms Bacher.coordinates_inner
#print axioms Bacher.space_finrank
#print axioms Bacher.pattern_injective
#print axioms Bacher.pattern_card
