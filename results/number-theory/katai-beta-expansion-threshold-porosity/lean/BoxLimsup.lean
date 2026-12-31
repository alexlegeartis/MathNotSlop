import Dimension
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace Katai
noncomputable section

-- In addition to the cover-exponent definition, use the conventional actual
-- minimal number of closed intervals of length epsilon and logarithmic limsup.
def coverNumber (E : Set ℝ) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset ℝ,Covers E ε F ∧ F.card≤n}

def boxRatio (E : Set ℝ) (ε : ℝ) : ℝ :=
  Real.log (max 1 (coverNumber E ε : ℝ)) / Real.log (ε⁻¹)

def upperBoxDimLimsup (E : Set ℝ) : ℝ :=
  Filter.limsup (boxRatio E) (𝓝[>] (0:ℝ))

theorem coverNumber_le {E : Set ℝ} {ε : ℝ} {F : Finset ℝ} (hc : Covers E ε F) :
    coverNumber E ε≤F.card := Nat.sInf_le ⟨F,hc,le_rfl⟩

theorem ratio_nonneg {E : Set ℝ} {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) : 0≤boxRatio E ε := by
  unfold boxRatio
  exact div_nonneg (Real.log_nonneg (le_max_left _ _))
    (Real.log_pos ((one_lt_inv₀ hε).mpr hε1)).le

theorem cover_exponent_eventual_ratio {E : Set ℝ} {s : ℝ} (h : s∈CoverExponents E)
    {δ : ℝ} (hδ : 0<δ) : ∀ᶠ ε in 𝓝[>] (0:ℝ),boxRatio E ε≤s+δ := by
  obtain ⟨hs,C,hC,r,hr,hcover⟩ := h
  let C' := max C 1
  have hC' : 0<C' := hC.trans_le (le_max_left _ _)
  have hC'1 : 1≤C' := le_max_right _ _
  have logC : 0≤Real.log C' := Real.log_nonneg hC'1
  let d := min r (min 1 (Real.exp (-(Real.log C'+1)/δ)))
  have hd : 0<d := lt_min hr (lt_min zero_lt_one (Real.exp_pos _))
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε<d :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  filter_upwards [he,hp] with ε hεd hε
  have hεr : ε≤r := hεd.le.trans (min_le_left _ _)
  have hε1 : ε<1 := hεd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεexp : ε<Real.exp (-(Real.log C'+1)/δ) :=
    hεd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨F,hF,hcard⟩ := hcover ε hε hεr
  have hN : (coverNumber E ε : ℝ)≤(F.card:ℝ) := by exact_mod_cast coverNumber_le hF
  have hpow : 0<ε^(-s) := Real.rpow_pos_of_pos hε _
  have hp1 : 1≤ε^(-s) := by
    calc
      1 = ε^(0:ℝ) := (Real.rpow_zero ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε1.le (neg_nonpos.mpr hs)
  have hmax : max 1 (coverNumber E ε : ℝ)≤C'*ε^(-s) := by
    apply max_le
    · have h1 := mul_le_mul_of_nonneg_right hC'1 hpow.le
      linarith
    · exact (hN.trans hcard).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le)
  have hmaxp : 0<max 1 (coverNumber E ε : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  have hl := Real.log_le_log hmaxp hmax
  rw [Real.log_mul hC'.ne' hpow.ne',Real.log_rpow hε] at hl
  have hlog := Real.log_lt_log hε hεexp
  rw [Real.log_exp] at hlog
  have hsm := (lt_div_iff₀ hδ).mp hlog
  have hden : 0<Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  unfold boxRatio
  apply (div_le_iff₀ hden).mpr
  rw [Real.log_inv] at *
  nlinarith only [hl,hsm]

theorem box_limsup_le_exponent {E : Set ℝ} {s : ℝ} (h : s∈CoverExponents E) :
    upperBoxDimLimsup E≤s := by
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),ε<1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  have h0 : ∀ᶠ ε in 𝓝[>] (0:ℝ),0≤boxRatio E ε := by
    filter_upwards [he,hp] with ε hε1 hε using ratio_nonneg hε hε1
  have hco : (𝓝[>] (0:ℝ)).IsCoboundedUnder (·≤·) (boxRatio E) :=
    isCoboundedUnder_le_of_eventually_le _ h0
  unfold upperBoxDimLimsup
  by_contra! hn
  let δ := (Filter.limsup (boxRatio E) (𝓝[>] (0:ℝ))-s)/2
  have hδ : 0<δ := by unfold δ; linarith
  have hle := limsup_le_of_le hco (cover_exponent_eventual_ratio h hδ)
  unfold δ at hle
  linarith

theorem upper_box_limsup_from_grid {E : Set ℝ} {M c : ℝ} (hM : 0<M) (hE : E⊆Icc 0 M)
    (por : UniformPorous E M c) {N : ℕ} (hN : 2≤N)
    (hsmall : (N:ℝ)⁻¹<c/3) :
    upperBoxDimLimsup E≤gridExponent N :=
  box_limsup_le_exponent (grid_cover_exponent hM hE por hN hsmall)

#print axioms upper_box_limsup_from_grid
end
end Katai
