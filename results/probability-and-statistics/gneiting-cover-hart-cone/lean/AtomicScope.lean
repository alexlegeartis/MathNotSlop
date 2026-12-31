import Base
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

/-- Only the upper inequality on the actual two-atom probability measures.
This exactly belongs to the source even if a general separately measurable
loss does not provide a jointly measurable random-pair integrand. -/
def AtomicUpper {X : Type*} [MeasurableSpace X] (L : Loss X) : Prop :=
  ∀a b (p : ℝ),0≤p→p≤1→Beta L (twoAtom a b p)≤2*Alpha L (twoAtom a b p)

theorem actual_atomic_upper {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Loss X} (h : CoverHartClass L) : AtomicUpper L :=
  fun a b p hp hp1=>(h.2.2.2 _ (twoAtom_radon a b p hp hp1)).2

theorem atom_test_at {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Loss X} (hL : Nonneg L) (hd : DiagonalZero L) (h : AtomicUpper L)
    (a b c : X) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    p*(1-p)*(L a b+L b a)≤2*(p*L c a+(1-p)*L c b) := by
  have H := (h a b p hp hp1).trans (mul_le_mul_right (iInf_le (Risk L (twoAtom a b p)) c) 2)
  rw [beta_twoAtom L hL hd a b p hp hp1,risk_twoAtom L hL a b c p hp hp1,
    ←show ENNReal.ofReal 2=2 from by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] at H
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) (add_nonneg (hL a b) (hL b a))),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hp (hL c a)) (mul_nonneg (sub_nonneg.mpr hp1) (hL c b))))] at H'

/-- More general direct statement: finite nonnegative zero-diagonal
losses satisfying the exact two-atom tests alone are symmetric.
All hypotheses are source-necessary, not added regularity assumptions. -/
theorem symmetry_of_atomic_tests {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Loss X} (hL : Nonneg L) (hd : DiagonalZero L) (h : AtomicUpper L) : SymmetricLoss L :=
  symmetry_from_real_tests hL hd (atom_test_at hL hd h)

/-- The actual two-atom measure is also outer regular, even without
local compactness. Exclude only the finitely many support points
not belonging to the measurable set. -/
theorem twoAtom_outerRegular {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (a b : X) (p : ℝ) :
    (twoAtom a b p).OuterRegular := by
  constructor
  intro s hs r hr
  let K := ({a,b}:Set X) \ s
  let U := Kᶜ
  have hKf : K.Finite := ((Set.finite_singleton b).insert a).subset sdiff_subset
  have ho : IsOpen U := hKf.isClosed.isOpen_compl
  refine ⟨U,?_,ho,?_⟩
  · intro x hx hx'
    exact hx'.2 hx
  · rw [twoAtom_apply a b p U ho.measurableSet,twoAtom_apply a b p s hs] at *
    classical
    simpa [U,K,Set.indicator_apply] using hr

end
end CoverHart
