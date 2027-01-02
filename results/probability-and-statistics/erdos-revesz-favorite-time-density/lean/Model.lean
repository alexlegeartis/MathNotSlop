import NB
import Mathlib.MeasureTheory.Measure.Map
namespace ER
open scoped ENNReal
open MeasureTheory Set

def nearest (f : Path) : Prop :=
  f 0 = 0 ∧ ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1

/-- Law of the simple symmetric walk specified by all initial increment cylinders. -/
def WalkLaw (μ : Measure Path) : Prop :=
  (∀ᵐ f ∂μ, nearest f) ∧
  ∀ (n : ℕ) (u : Fin n → Bool),
    μ {f | f 0 = 0 ∧ ∀ i : Fin n, f (i.val+1) = f i.val + (if u i then 1 else -1)} =
    (1/2 : ℝ≥0∞)^n

/-- Independent fair departure bits, specified on finite coordinate sets. -/
def StackFair (ν : Measure Stack) : Prop :=
  ∀ (I : Finset (ℤ × ℕ)) (u : ℤ × ℕ → Bool),
    ν {s | ∀ i ∈ I, s i.1 i.2 = u i} = (1/2 : ℝ≥0∞)^I.card

/-- The standard independent site-stack construction of the walk (Dolgopyat, §2.4, p.19). -/
structure Realization (μ : Measure Path) where
  joint : Measure (Path × Stack)
  prob : IsProbabilityMeasure joint
  marginal : Measure.map Prod.fst joint = μ
  fair : StackFair (Measure.map Prod.snd joint)
  follows_ae : ∀ᵐ w ∂joint, nearest w.1 ∧ follows w.1 w.2

def StackInput : Prop :=
  ∀ μ : Measure Path, IsProbabilityMeasure μ → WalkLaw μ → Nonempty (Realization μ)

def reflPath (f : Path) : Path := fun i => -f i

/-- Invariance under reflection of independent symmetric increments. -/
def ReflectInput : Prop :=
  ∀ μ : Measure Path, IsProbabilityMeasure μ → WalkLaw μ → Measure.map reflPath μ = μ

lemma refl_meas : Measurable reflPath := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).neg

lemma occ_refl (f : Path) (n : ℕ) (x : ℤ) :
    occ (reflPath f) n (-x) = occ f n x := by
  simp [occ,reflPath]

lemma height_refl (f : Path) (n : ℕ) : height (reflPath f) n = height f n := by
  unfold height
  apply congrArg ((Finset.range n).sup)
  funext i
  exact occ_refl f n (f i)

lemma two_refl (f : Path) (n h : ℕ) (x : ℤ) :
    two f n x h ↔ two (reflPath f) n (-x) h := by
  have H (g : Path) (v : ℤ) : two g n v h → two (reflPath g) n (-v) h := by
    rintro ⟨hx,hh,y,hy,hyh,hu⟩
    refine ⟨(occ_refl g n v).trans hx,(height_refl g n).trans hh,-y,by simp [hy],
      (occ_refl g n y).trans hyh,?_⟩
    intro z hz
    have e : occ g n (-z) = h := by rw [← occ_refl g n (-z),neg_neg]; exact hz
    rcases hu (-z) e with E|E
    · left; omega
    · right; omega
  constructor
  · exact H f x
  · intro h'
    have h'' := H (reflPath f) (-x) h'
    rw [show reflPath (reflPath f) = f by funext i; simp [reflPath],neg_neg] at h''; exact h''

end ER
