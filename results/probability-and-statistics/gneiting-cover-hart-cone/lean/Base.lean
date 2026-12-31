import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

abbrev Loss (X : Type*) := X→X→ℝ
def Nonneg {X : Type*} (L : Loss X) : Prop := ∀a b,0≤L a b
def DiagonalZero {X : Type*} (L : Loss X) : Prop := ∀a,L a a=0
def SymmetricLoss {X : Type*} (L : Loss X) : Prop := ∀a b,L a b=L b a
def SeparateMeasurable {X : Type*} [MeasurableSpace X] (L : Loss X) : Prop :=
  (∀a,Measurable (L a)) ∧ ∀b,Measurable (fun a=>L a b)

/-- A finite inner-regular Borel probability on the actual Hausdorff space.
For probabilities, this is Radon (compact sets are closed in Hausdorff spaces). -/
def RadonProb {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  μ univ=1 ∧ μ.InnerRegular

def Risk {X : Type*} [MeasurableSpace X] (L : Loss X) (μ : Measure X) (a : X) : ℝ≥0∞ :=
  ∫⁻b,ENNReal.ofReal (L a b) ∂μ
def Alpha {X : Type*} [MeasurableSpace X] (L : Loss X) (μ : Measure X) : ℝ≥0∞ :=
  ⨅a,Risk L μ a
def Beta {X : Type*} [MeasurableSpace X] (L : Loss X) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻a,Risk L μ a ∂μ

/-- Definition 2.1, with extended nonnegative expectations and separately
measurable loss. In the atomic and finite cases used in the proof, the
independent-pair expectation is exactly this iterated integral. -/
def CoverHartClass {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (L : Loss X) : Prop :=
  Nonneg L ∧ DiagonalZero L ∧ SeparateMeasurable L ∧
  ∀μ : Measure X,RadonProb μ→Alpha L μ≤Beta L μ ∧ Beta L μ≤2*Alpha L μ

theorem upper_at {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {L : Loss X}
    (h : CoverHartClass L) {μ : Measure X} (hμ : RadonProb μ) (a : X) :
    Beta L μ≤2*Risk L μ a :=
  ((h.2.2.2 μ hμ).2).trans (mul_le_mul_right (iInf_le _ a) 2)

theorem upper_from_all {X : Type*} [MeasurableSpace X] (L : Loss X) (μ : Measure X)
    (h : ∀a,Beta L μ≤2*Risk L μ a) : Beta L μ≤2*Alpha L μ := by
  unfold Alpha
  rw [ENNReal.mul_iInf_of_ne (by norm_num : (2:ℝ≥0∞)≠0) (by simp : (2:ℝ≥0∞)≠∞)]
  exact le_iInf h

theorem lower_universal {X : Type*} [MeasurableSpace X] (L : Loss X) (μ : Measure X)
    (hμ : μ univ=1) : Alpha L μ≤Beta L μ := by
  have H := lintegral_mono (μ:=μ) (fun a=>iInf_le (Risk L μ) a)
  change (∫⁻_ : X,Alpha L μ ∂μ)≤Beta L μ at H
  rwa [lintegral_const,hμ,mul_one] at H

def twoAtom {X : Type*} [MeasurableSpace X] (a b : X) (p : ℝ) : Measure X :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1-p) • Measure.dirac b

theorem twoAtom_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (p : ℝ) (s : Set X) (hs : MeasurableSet s) :
    twoAtom a b p s = ENNReal.ofReal p*(s.indicator 1 a)+
      ENNReal.ofReal (1-p)*(s.indicator 1 b) := by
  classical
  rw [twoAtom,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp [Measure.dirac_apply' _ hs,smul_eq_mul]

theorem twoAtom_radon {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (a b : X) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) : RadonProb (twoAtom a b p) := by
  refine ⟨?_,⟨?_⟩⟩
  · rw [twoAtom_apply a b p univ MeasurableSet.univ]
    simp only [Set.indicator_univ,Pi.one_apply,mul_one,←ENNReal.ofReal_add hp (sub_nonneg.mpr hp1),add_sub_cancel]
    simp
  · intro s hs r hr
    let K := s∩({a,b}:Set X)
    have hKf : K.Finite := ((Set.finite_singleton b).insert a).subset inter_subset_right
    have hK : IsCompact K := hKf.isCompact
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    refine ⟨K,inter_subset_left,hK,?_⟩
    rw [twoAtom_apply a b p K hKm,twoAtom_apply a b p s hs] at *
    classical
    simpa [K,Set.indicator_apply] using hr

theorem lintegral_twoAtom {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (p : ℝ) (f : X→ℝ≥0∞) :
    (∫⁻x,f x ∂twoAtom a b p)=ENNReal.ofReal p*f a+ENNReal.ofReal (1-p)*f b := by
  rw [twoAtom,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac,lintegral_dirac,smul_eq_mul,smul_eq_mul]

theorem risk_twoAtom {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (L : Loss X) (hL : Nonneg L) (a b c : X) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    Risk L (twoAtom a b p) c=ENNReal.ofReal (p*L c a+(1-p)*L c b) := by
  rw [Risk,lintegral_twoAtom,←ENNReal.ofReal_mul hp,←ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
    ←ENNReal.ofReal_add (mul_nonneg hp (hL c a)) (mul_nonneg (sub_nonneg.mpr hp1) (hL c b))]

theorem beta_twoAtom {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (L : Loss X) (hL : Nonneg L) (hd : DiagonalZero L) (a b : X)
    (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    Beta L (twoAtom a b p)=ENNReal.ofReal (p*(1-p)*(L a b+L b a)) := by
  rw [Beta,lintegral_twoAtom,risk_twoAtom L hL a b a p hp hp1,risk_twoAtom L hL a b b p hp hp1]
  rw [hd a,hd b,mul_zero,zero_add,mul_zero,add_zero,←ENNReal.ofReal_mul hp,
    ←ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
  rw [←ENNReal.ofReal_add (mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hp1) (hL a b)))
    (mul_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp (hL b a)))]
  congr 1; ring

/-- The actual two-atom implication of Definition 2.1. All expectations
are finite on the two-atom support even if the full loss is unbounded. -/
theorem atomic_upper {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {L : Loss X} (h : CoverHartClass L) (a b c : X)
    (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    p*(1-p)*(L a b+L b a)≤2*(p*L c a+(1-p)*L c b) := by
  have H:=upper_at h (twoAtom_radon a b p hp hp1) c
  rw [beta_twoAtom L h.1 h.2.1 a b p hp hp1,risk_twoAtom L h.1 a b c p hp hp1,
    ←show ENNReal.ofReal 2=2 from by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] at H
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) (add_nonneg (h.1 a b) (h.1 b a))),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hp (h.1 c a)) (mul_nonneg (sub_nonneg.mpr hp1) (h.1 c b))))] at H'

/-- A single explicit two-atom choice replaces the limiting argument. -/
theorem symmetry_from_real_tests {X : Type*} {L : Loss X} (hL : Nonneg L) (hd : DiagonalZero L)
    (test : ∀a b c (p : ℝ),0≤p→p≤1→
      p*(1-p)*(L a b+L b a)≤2*(p*L c a+(1-p)*L c b)) : SymmetricLoss L := by
  have le (a b : X) : L a b≤L b a := by
    by_contra! hgt
    let x := L a b
    let y := L b a
    have hx : 0≤x := hL a b
    have hy : 0≤y := hL b a
    have hxy : y<x := hgt
    have hs : 0<x+y := by linarith
    let p := (x-y)/(2*(x+y))
    have hp : 0<p := div_pos (sub_pos.mpr hxy) (by positivity)
    have hp1 : p<1 := (div_lt_one (by positivity : 0<2*(x+y))).mpr (by linarith)
    have H := test a b b p hp.le hp1.le
    rw [hd b,mul_zero,add_zero] at H
    change p*(1-p)*(x+y)≤2*(p*y) at H
    have H' : (1-p)*(x+y)≤2*y := by
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [H]
    have hpe : p*(x+y)=(x-y)/2 := by dsimp [p]; field_simp [hs.ne']
    nlinarith only [H',hpe,hxy]
  exact fun a b=>le_antisymm (le a b) (le b a)
/-- Thus the original symmetry question is resolved over every Hausdorff Borel space. -/
theorem symmetry {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {L : Loss X} (h : CoverHartClass L) : SymmetricLoss L :=
  symmetry_from_real_tests h.1 h.2.1 (atomic_upper h)
end
end CoverHart
