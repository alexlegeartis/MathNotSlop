import Base
import Support
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
open scoped ENNReal
open MeasureTheory Filter Finset
namespace EPPF

abbrev Mass := (ℕ → ℝ≥0∞) × ℝ≥0∞

noncomputable def paint (l : List ℕ) (s : Mass) : ℝ≥0∞ := ∑' f, term s.1 s.2 l f

def ProperMass (s : Mass) : Prop := Antitone s.1 ∧ s.2 + ∑' i, s.1 i = 1

structure PaintLaw where
  μ : Measure Mass
  prob : IsProbabilityMeasure μ
  proper : ∀ᵐ s ∂μ, ProperMass s

def Represents (R : PaintLaw) (P : Law) : Prop :=
  ∀ l, ENNReal.ofReal (P.p l) = ∫⁻ s, paint l s ∂R.μ

-- Classical Kingman representation, Pitman (2006), §2.2, Theorem 2.2
-- and the following bijection (2.13). Formulas are the direct cylinder
-- probabilities under the ranked-mass paintbox; no support rule assumed.
def KingmanInput : Prop :=
  (∀ P : Law, ∃ R : PaintLaw, Represents R P) ∧
  (∀ R : PaintLaw, ∃ P : Law, Represents R P)

def Eligible (s : Mass) (l : List ℕ) : Prop :=
  capacity s.1 l.length ∨ (0 < s.2 ∧ capacity s.1 (nonsing l))

theorem paint_measurable (l : List ℕ) : Measurable (paint l) := by
  classical
  unfold paint
  refine Measurable.tsum fun f => ?_
  unfold term
  by_cases h : Valid l f
  · simp only [if_pos h]
    refine Finset.measurable_prod _ fun j _ => ?_
    cases H : f j with
    | none => simpa [H] using (measurable_snd : Measurable (Prod.snd : Mass → ℝ≥0∞))
    | some a =>
      simp only [H]
      exact ((measurable_pi_apply a).comp measurable_fst).pow_const _
  · simp only [if_neg h]
    exact measurable_const

theorem p_zero_iff (R : PaintLaw) (P : Law) (h : Represents R P) (l : List ℕ) :
    P.p l = 0 ↔ ∀ᵐ s ∂R.μ, ¬ Eligible s l := by
  have E : P.p l = 0 ↔ ENNReal.ofReal (P.p l) = 0 := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h => h.le,fun h => le_antisymm h (P.nonneg l)⟩
  rw [E,h l,lintegral_eq_zero_iff (paint_measurable l)]
  constructor
  · intro H
    filter_upwards [H,R.proper] with s hzero hpr
    change paint l s = 0 at hzero
    unfold Eligible
    rw [← paint_pos s.1 hpr.1 s.2 l]
    exact not_lt_of_ge (show (∑' f, term s.1 s.2 l f) ≤ 0 from hzero.le)
  · intro H
    filter_upwards [H,R.proper] with s hno hpr
    change paint l s = 0
    unfold Eligible at hno
    rw [← paint_pos s.1 hpr.1 s.2 l] at hno
    exact le_antisymm (le_of_not_gt hno) bot_le

theorem p_pos_iff (R : PaintLaw) (P : Law) (h : Represents R P) (l : List ℕ) :
    0 < P.p l ↔ ¬ (∀ᵐ s ∂R.μ, ¬ Eligible s l) := by
  rw [← p_zero_iff R P h l]
  exact ⟨ne_of_gt,fun h => lt_of_le_of_ne (P.nonneg l) (Ne.symm h)⟩

def Possible (R : PaintLaw) (m : ℕ) : Prop :=
  ¬ (∀ᵐ s ∂R.μ, ¬ capacity s.1 m)

theorem p_pos_of_possible (R : PaintLaw) (P : Law) (h : Represents R P)
    (l : List ℕ) (hp : Possible R l.length) : 0 < P.p l := by
  rw [p_pos_iff R P h]
  intro H
  exact hp (H.mono fun s hs hcap => hs (Or.inl hcap))

theorem possible_mono (R : PaintLaw) {i j : ℕ} (h : i≤j)
    (hj : Possible R j) : Possible R i := by
  intro hi
  exact hj (hi.mono fun s hs hcap => hs (fun a ha => hcap a (ha.trans_le h)))

def OneAtom (R : PaintLaw) : Prop := ∀ᵐ s ∂R.μ, ¬ capacity s.1 2

def TwoOrDust (R : PaintLaw) : Prop :=
  ∀ᵐ s ∂R.μ, ¬ capacity s.1 3 ∧ (s.2=0 ∨ ¬ capacity s.1 1)

def DustFree (R : PaintLaw) : Prop := ∀ᵐ s ∂R.μ, s.2=0

def InfiniteBlocks (R : PaintLaw) : Prop :=
  ∀ᵐ s ∂R.μ, 0<s.2 ∨ ∀ k, capacity s.1 k

end EPPF
