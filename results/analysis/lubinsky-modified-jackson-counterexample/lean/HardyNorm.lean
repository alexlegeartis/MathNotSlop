import Density
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

open scoped ENNReal
open Filter Set MeasureTheory
namespace Jackson
noncomputable section

def LocAC (f : ℝ → ℝ) : Prop := ∀ a b, AbsolutelyContinuousOnInterval f a b

def wn (W f : ℝ → ℝ) (x : ℝ) := f x * W x
def pn (p : ℝ≥0∞) (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ := (eLpNorm f p μ).toReal
def pw (p : ℝ≥0∞) (W f : ℝ → ℝ) := pn p volume (wn W f)
def ptailset (R : ℝ) : Set ℝ := {x | R ≤ |x|}
def ptail (p : ℝ≥0∞) (W f : ℝ → ℝ) (R : ℝ) :=
  pn p (volume.restrict (ptailset R)) (wn W f)

theorem LocAC.cont {f : ℝ → ℝ} (hf : LocAC f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (hf (x-1) (x+1)).continuousOn.continuousAt
  rw [uIcc_of_le (by linarith : x-1≤x+1)]
  exact Icc_mem_nhds (by linarith) (by linarith)

theorem LocAC.scale {f : ℝ → ℝ} (hf : LocAC f) (c : ℝ) :
    LocAC (fun x => c*f x) := fun a b => (hf a b).const_mul c

theorem pn_nonneg (p : ℝ≥0∞) (μ : Measure ℝ) (f : ℝ → ℝ) : 0 ≤ pn p μ f :=
  ENNReal.toReal_nonneg

theorem pn_add {p : ℝ≥0∞} {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hp : 1≤p) (hf : MemLp f p μ) (hg : MemLp g p μ) :
    pn p μ (f+g) ≤ pn p μ f + pn p μ g := by
  unfold pn
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp)

theorem pn_scale (p : ℝ≥0∞) (μ : Measure ℝ) (c : ℝ) (f : ℝ → ℝ) :
    pn p μ (fun x => c*f x) = |c| * pn p μ f := by
  unfold pn
  change (eLpNorm (c • f) p μ).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul]
  simp [Real.norm_eq_abs]

theorem pn_mono {p : ℝ≥0∞} {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hg : MemLp g p μ) (h : ∀ x, |f x|≤|g x|) :
    pn p μ f ≤ pn p μ g := by
  apply ENNReal.toReal_mono hg.eLpNorm_ne_top
  exact eLpNorm_mono (by simpa only [Real.norm_eq_abs] using h)

theorem pn_restrict {p : ℝ≥0∞} {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : MemLp f p μ) (s : Set ℝ) :
    pn p (μ.restrict s) f ≤ pn p μ f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

theorem tail_measurable (R : ℝ) : MeasurableSet (ptailset R) :=
  (isClosed_le continuous_const continuous_abs).measurableSet

theorem tail_positive {p : ℝ≥0∞} (hp : 1≤p) {W : ℝ → ℝ}
    (hW : ∀x,0<W x) (hM : MemLp W p volume) (R : ℝ) :
    0 < pn p (volume.restrict (ptailset R)) W := by
  have hm := hM.restrict (ptailset R)
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  by_contra! h
  have hz : pn p (volume.restrict (ptailset R)) W = 0 := le_antisymm h ENNReal.toReal_nonneg
  have hz' : eLpNorm W p (volume.restrict (ptailset R)) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp hz with he|he
    · exact he
    · exact (hm.eLpNorm_ne_top he).elim
  have hae := (eLpNorm_eq_zero_iff hm.aestronglyMeasurable hp0).mp hz'
  have hv : volume.restrict (ptailset R) univ = 0 := by
    have hh : ∀ᵐ x ∂(volume.restrict (ptailset R)), False := hae.mono (fun x hx => (ne_of_gt (hW x) hx).elim)
    simpa [ae_iff] using hh
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hv
  have hsub : Ioo (max R 0+1) (max R 0+2) ⊆ ptailset R := by
    intro x hx
    have hR : R≤max R 0 := le_max_left _ _
    have h0 : 0≤max R 0 := le_max_right _ _
    change R≤|x|
    rw [abs_of_pos (by linarith [hx.1])]
    linarith [hx.1]
  have hh := measure_mono (μ:=volume) hsub
  rw [hv, Real.volume_Ioo] at hh
  have he : max R 0+2-(max R 0+1)=1 := by ring
  rw [he, ENNReal.ofReal_one] at hh
  exact (not_le_of_gt zero_lt_one) hh

def Hardy (p : ℝ≥0∞) (W : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, LocAC f → MemLp (wn W (deriv f)) p volume →
    MemLp (wn W (fun x => f x-f 0)) p volume ∧
    pw p W (fun x => f x-f 0) ≤ C*pw p W (deriv f)

def CompactDensity (p : ℝ≥0∞) (W : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → ∀ ε : ℝ, 0<ε →
    ∃ P : Polynomial ℝ, MemLp (wn W (fun x => g x-P.eval x)) p volume ∧
    pw p W (fun x => g x-P.eval x)<ε

/-- Classical one-dimensional compact Sobolev embedding on bounded intervals,
followed by multiplication by a fixed compactly supported continuous function.
The positive continuous weight is bounded above and below on the cutoff support. -/
def CompactCutoffInput : Prop :=
  ∀ (p : ℝ≥0∞) (W χ : ℝ → ℝ) (s : Set (ℝ → ℝ)) (B : ℝ),
    1≤p → Continuous W → (∀x,0<W x) →
    Continuous χ → HasCompactSupport χ →
    (∀ f ∈ s, LocAC f ∧ MemLp (wn W f) p volume ∧
      MemLp (wn W (deriv f)) p volume ∧ pw p W f≤B ∧ pw p W (deriv f)≤B) →
    ∀ ε : ℝ, 0<ε → ∃ n : ℕ, ∃ u : Fin n → ℝ → ℝ,
      (∀ i, u i ∈ s) ∧ ∀ f ∈ s, ∃ i, pw p W (fun x => χ x*(f x-u i x))<ε

def cut (R : ℝ) (x : ℝ) := max 0 (min 1 (R+1-|x|))
theorem cut_cont (R : ℝ) : Continuous (cut R) := by
  unfold cut
  fun_prop
theorem cut_compact (R : ℝ) : HasCompactSupport (cut R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-(|R|+1)) (b:=|R|+1))
  intro x hx
  have h : cut R x ≠ 0 := hx
  unfold cut at h
  have h' : R+1 - |x| > 0 := by
    by_contra! hh
    exact h (max_eq_left (le_trans (min_le_right _ _) hh))
  exact ⟨by linarith [neg_abs_le x, le_abs_self R], by linarith [le_abs_self x, le_abs_self R]⟩
theorem cut_bounds (R x : ℝ) : 0≤cut R x ∧ cut R x≤1 := by
  unfold cut
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem cut_one {R x : ℝ} (hx : |x|≤R) : cut R x=1 := by
  unfold cut
  rw [min_eq_left (by linarith),max_eq_right (by norm_num)]

end
end Jackson
