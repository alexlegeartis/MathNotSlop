module

public import Weiss.Stationary
public import Weiss.Dyadic

/-!
# Identifications for the original formulation

The positive root is unique. The stochastic convolution is unique as an
L² class at each time. Restriction of the parameter set gives each sector.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped lp

namespace Weiss

theorem root_unique (R : H →L[ℝ] H) (hp : R.IsPositive) (hs : R ∘L R = L) :
    R = root := by
  have he (i : ℕ) : R (unitVec ℝ i) = Real.sqrt (a i) • unitVec ℝ i := by
    let e := unitVec ℝ i
    let r := Real.sqrt (a i)
    have hr : 0 < r := Real.sqrt_pos.2 (a_pos i)
    have hr2 : r * r = a i := Real.mul_self_sqrt (a_pos i).le
    have hL : L e = a i • e := L_basis i
    let y := R e - r • e
    have hy : R y = (-r) • y := by
      have hR : R (R e) = a i • e := by
        change (R ∘L R) e = _
        rw [hs, hL]
      unfold y
      rw [map_sub, map_smul, hR, neg_smul, smul_sub, smul_smul, hr2, neg_sub]
    apply sub_eq_zero.mp
    by_contra hn
    have hi := hp.inner_nonneg_left y
    rw [hy, real_inner_smul_left] at hi
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (real_inner_self_pos.mpr hn)).not_ge hi
  ext x i
  have hr : inner ℝ (R (unitVec ℝ i)) x = inner ℝ (unitVec ℝ i) (R x) :=
    hp.isSymmetric _ _
  rw [← basis_inner i (R x), ← hr, he, real_inner_smul_left, basis_inner]
  rfl

def Radonifying (C : H →L[ℝ] H) : Prop :=
  ∃ u : HilbertBasis ℕ ℝ H, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (h : ∀ i, StdNormal (X i) P), iIndepFun X P →
    Summable (fun i => times (h i) (C (u i)))

/-- Condition (b), in graph form to avoid totalizing an unbounded inverse. -/
def HalfRadonifying : Prop :=
  ∃ R C : H →L[ℝ] H, R.IsPositive ∧ R ∘L R = L ∧ R ∘L C = B ∧ Radonifying C

theorem no_half : ¬ HalfRadonifying := by
  rintro ⟨R, C, hp, hs, hb, _⟩
  rw [root_unique R hp hs] at hb
  exact range_obstruction ⟨C (unitVec ℝ 0), by rw [← hb]; rfl⟩

theorem noncommuting : L ∘L B ≠ B ∘L L := by
  intro h
  have hz := congrArg (fun F : H →L[ℝ] H => F (unitVec ℝ 0) 1) h
  simp only [ContinuousLinearMap.comp_apply, L_basis, map_smul, L_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hz
  have hn := lt_of_lt_of_le (mul_pos (b_pos 0) (b_pos 1)) (B_entry_le 0 1)
  have hh := mul_right_cancel₀ hn.ne' hz
  norm_num [a] at hh

lemma mild_unique {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Isonormal K P} {Y Z : ℝ → Lp H 2 P} (h : Mild W Y) (k : Mild W Z)
    (t : ℝ) (ht : 0 ≤ t) : Y t = Z t := by
  have he (i : ℕ) : ∀ᵐ ω ∂P, Y t ω i = Z t ω i := by
    have h1 := (coord i).coeFn_compLpL (Y t)
    rw [h t ht i, ← k t ht i] at h1
    exact h1.symm.trans ((coord i).coeFn_compLpL (Z t))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact lp.ext (funext hω)

def onSector (θ : ℝ) (hθ : θ < Real.pi / 2) (z : sector θ) : H →L[ℝ] HC :=
  T ⟨z, right_sector hθ z.property.1 z.property.2⟩

theorem all_sectors (θ : ℝ) (_h : 0 < θ) (hθ : θ < Real.pi / 2) :
    UniformGamma (onSector θ hθ) := by
  intro u z
  exact uniform u (fun i => ⟨z i, right_sector hθ (z i).property.1 (z i).property.2⟩)

end Weiss
