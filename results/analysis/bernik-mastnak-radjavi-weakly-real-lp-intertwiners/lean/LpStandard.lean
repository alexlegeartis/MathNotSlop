import LpCoords
import Intervals
import Standard
namespace BMR
open Complex MeasureTheory
open scoped ENNReal
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]

def actualCoords : RealCoords (ComplexLp p) (RealLp p) := lpCoords p unitMeasure

lemma standard_ae (z : ComplexLp p) :
    z ∈ standardReal (actualCoords p) ↔ ∀ᵐ a ∂unitMeasure, (z a).im=0 := by
  rw [standard_mem]
  change Complex.imCLM.compLpL p unitMeasure z=0 ↔ _
  constructor
  · intro h
    have H := Complex.imCLM.coeFn_compLpL z (p := p) (μ := unitMeasure)
    rw [h] at H
    filter_upwards [H,Lp.coeFn_zero (μ := unitMeasure) (p := p) (E := ℝ)] with a ha hz
    exact ha.symm.trans hz
  · intro h
    apply Lp.ext
    filter_upwards [h,Complex.imCLM.coeFn_compLpL z (p := p) (μ := unitMeasure),
      Lp.coeFn_zero (μ := unitMeasure) (p := p) (E := ℝ)] with a ha hi hz
    rw [hi,hz]
    exact ha

def realCast : RealLp p →L[ℝ] ComplexLp p := Complex.ofRealCLM.compLpL p unitMeasure

lemma standard_range :
    (standardReal (actualCoords p) : Set (ComplexLp p)) = Set.range (realCast p) := by
  ext z
  change z ∈ standardReal (actualCoords p) ↔ z ∈ Set.range (realCast p)
  rw [standard_ae]
  constructor
  · intro h
    let x := Complex.reCLM.compLpL p unitMeasure z
    refine ⟨x,?_⟩
    apply Lp.ext
    filter_upwards [h,Complex.reCLM.coeFn_compLpL z (p := p) (μ := unitMeasure),
      Complex.ofRealCLM.coeFn_compLpL x (p := p) (μ := unitMeasure)] with a ha hr hc
    change (realCast p x) a = z a
    change (Complex.ofRealCLM.compLpL p unitMeasure x) a = z a
    rw [hc,hr]
    exact real_of_im_zero ha
  · rintro ⟨x,rfl⟩
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL x (p := p) (μ := unitMeasure)] with a ha
    change ((Complex.ofRealCLM.compLpL p unitMeasure x) a).im=0
    simp [ha]
end
end BMR
