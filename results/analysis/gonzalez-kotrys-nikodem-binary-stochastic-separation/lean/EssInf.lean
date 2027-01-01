import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter MeasureTheory ENNReal
noncomputable section
namespace StochSep
variable {Ω ι : Type*} [MeasurableSpace Ω]

def BoundedSupInput (μ : Measure Ω) (ι : Type*) : Prop :=
  ∀ (F : ι→Ω→ℝ≥0∞), (∀ i,Measurable (F i)) → (∀ i w,F i w≤1) →
    ∃ g : Ω→ℝ≥0∞, Measurable g ∧ (∀ w,g w≤1) ∧
      (∀ i, ∀ᵐ w ∂μ,F i w≤g w) ∧
      ∀ h : Ω→ℝ≥0∞, (∀ i, ∀ᵐ w ∂μ,F i w≤h w) → ∀ᵐ w ∂μ,g w≤h w

def EssInf (μ : Measure Ω) (F : ι→Ω→ℝ) (z : Ω→ℝ) : Prop :=
  Measurable z ∧ (∀ i, ∀ᵐ w ∂μ,z w≤F i w) ∧
    ∀ h : Ω→ℝ, Measurable h → (∀ i, ∀ᵐ w ∂μ,h w≤F i w) → ∀ᵐ w ∂μ,h w≤z w

def radius (L U : Ω→ℝ) (w : Ω) : ℝ := max 0 (U w-L w)
def normF (L U : Ω→ℝ) (f : Ω→ℝ) (w : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (min (radius L U w) (max 0 (U w-f w))/(1+radius L U w))
def lowerTransform (L U : Ω→ℝ) (h : Ω→ℝ) (w : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (U w-h w)/(1+radius L U w))

theorem radius_nonneg (L U : Ω→ℝ) (w : Ω) : 0≤radius L U w := le_max_left _ _
theorem denom_pos (L U : Ω→ℝ) (w : Ω) : 0<1+radius L U w :=
  add_pos_of_pos_of_nonneg zero_lt_one (radius_nonneg L U w)

theorem normF_meas {L U f : Ω→ℝ} (hL : Measurable L) (hU : Measurable U) (hf : Measurable f) :
    Measurable (normF L U f) := by
  unfold normF radius
  exact ((measurable_const.max (hU.sub hL)).min (measurable_const.max (hU.sub hf)) |>.div
    (measurable_const.add (measurable_const.max (hU.sub hL)))).ennreal_ofReal

theorem normF_le_one (L U f : Ω→ℝ) (w : Ω) : normF L U f w≤1 := by
  unfold normF
  rw [←ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_one (denom_pos L U w)).mpr
  linarith [min_le_left (radius L U w) (max 0 (U w-f w))]

theorem normF_of_lower {L U f : Ω→ℝ} {w : Ω} (h : L w≤f w) :
    (normF L U f w).toReal=max 0 (U w-f w)/(1+radius L U w) := by
  unfold normF
  have H : max 0 (U w-f w)≤radius L U w := max_le_max le_rfl (sub_le_sub_left h _)
  rw [min_eq_right H,ENNReal.toReal_ofReal (div_nonneg (le_max_left _ _) (denom_pos L U w).le)]

theorem normF_le_transform {L U f h : Ω→ℝ} {w : Ω} (hle : h w≤f w) :
    normF L U f w≤lowerTransform L U h w := by
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (denom_pos L U w).le
  exact (min_le_right _ _).trans (max_le_max le_rfl (sub_le_sub_left hle _))

theorem essInf_of_boundedSup {μ : Measure Ω} {ι : Type*} (hsup : BoundedSupInput μ ι)
    (F : ι→Ω→ℝ) (hF : ∀ i, Measurable (F i)) (i₀ : ι)
    (L : Ω→ℝ) (hL : Measurable L) (hlo : ∀ i,∀ᵐ w ∂μ,L w≤F i w) :
    ∃ z, EssInf μ F z := by
  let U := F i₀
  let A := fun i=>normF L U (F i)
  have hU : Measurable U := hF i₀
  obtain ⟨g,hg,hg1,hmajor,hleast⟩ := hsup A (fun i=>normF_meas hL hU (hF i))
    (fun i w=>normF_le_one L U (F i) w)
  -- define the real bound with its positive denominator
  let Z := fun w=>U w-(g w).toReal*(1+radius L U w)
  refine ⟨Z,?_,?_,?_⟩
  · exact hU.sub (hg.ennreal_toReal.mul (measurable_const.add (measurable_const.max (hU.sub hL))))
  · intro i
    filter_upwards [hlo i,hmajor i] with w hl hh
    have hgfin : g w≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 w)
    have H := ENNReal.toReal_mono hgfin hh
    change (normF L U (F i) w).toReal≤(g w).toReal at H
    rw [normF_of_lower hl] at H
    have hmul := (div_le_iff₀ (denom_pos L U w)).mp H
    change U w-(g w).toReal*(1+radius L U w)≤F i w
    linarith [le_max_right 0 (U w-F i w)]
  · intro h hm hh
    have hup : ∀ᵐ w ∂μ,g w≤lowerTransform L U h w := hleast _ (fun i=>(hh i).mono fun _ e=>normF_le_transform e)
    filter_upwards [hh i₀,hup] with w hU' hG
    have H := ENNReal.toReal_mono (by unfold lowerTransform; exact ENNReal.ofReal_ne_top) hG
    unfold lowerTransform at H
    rw [ENNReal.toReal_ofReal (div_nonneg (le_max_left _ _) (denom_pos L U w).le),
      max_eq_right (sub_nonneg.mpr hU')] at H
    have hmul := (le_div_iff₀ (denom_pos L U w)).mp H
    change h w≤ U w-(g w).toReal*(1+radius L U w)
    linarith

end StochSep
