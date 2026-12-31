import CosMass
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
def lowerC (β p : ℝ) : ℝ := K β/4 * ((1/4:ℝ)^(1/p))
theorem lowerC_pos {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) : 0 < lowerC β p := by
  unfold lowerC
  positivity [K_pos hβ]
theorem lower_norm {β b p t : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (hp : 0 < p)
    (ht : 0 ≤ t) (htβ : t ≤ β) (j : ℕ) (hj : 2*(1+4*β) ≤ N j) :
    ENNReal.ofReal (lowerC β p * upperTerm β b p t j) ≤
      eLpNorm (U β b t) (ENNReal.ofReal p) volume := by
  let r := R β b j
  let Ω := w j/q r t
  let G := good (c β b j) r Ω
  let H := height β t j/4
  have hr : 0 < r := R_pos β b j
  have hΩ : 0 < Ω := by dsimp [Ω]; positivity [w_pos j,q_pos (r:=r) ht]
  have hQ : 0 < q r t := q_pos ht
  have hr1 : 1 ≤ r := R_one hβ.le hb j
  have hQub : q r t ≤ 1+4*β := q_upper hr1 ht htβ
  have hΩr : 2 ≤ Ω*r := by
    have h₁ : 2 ≤ Ω := by
      dsimp [Ω]
      apply (le_div_iff₀ hQ).2
      linarith only [hQub,hj,w_ge_N j]
    exact h₁.trans (le_mul_of_one_le_right hΩ.le hr1)
  have hG : MeasurableSet G := good_meas ..
  have hGvol : ENNReal.ofReal (r/4) ≤ volume G := good_measure hr hΩ hΩr
  have hH : 0 < H := by dsimp [H]; positivity [height_pos hβ t j]
  have hpoint (x : ℝ) : ‖G.indicator (fun _ : ℝ => H) x‖ ≤ ‖U β b t x‖ := by
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx,Real.norm_of_nonneg hH.le,Real.norm_eq_abs]
      apply U_lower hβ hb ht htβ j (good_abs hx)
      have hh := hx.2
      change 1/2 ≤ |Real.cos (Ω*(x-c β b j))| at hh
      simpa only [Ω,div_mul_eq_mul_div] using hh
    · simp [indicator_of_notMem hx]
  calc
    _ = ENNReal.ofReal H * ENNReal.ofReal (r/4) ^ (1/p) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hH.le]
      congr 1
      unfold lowerC upperTerm H height A
      rw [show r/4 = (1/4:ℝ)*r by ring, Real.mul_rpow (by norm_num) hr.le]
      have hrad : r^(1/p) = Real.exp ((β*w j^2+b*w j)*(1/p)) := by
        dsimp [r,R]
        rw [Real.exp_mul]
      rw [hrad]
      have hE : Real.exp ((β/p-t)*w j^2+(b/p)*w j-N j) =
          Real.exp (-N j)*Real.exp (-t*w j^2)*Real.exp ((β*w j^2+b*w j)*(1/p)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hE]
      ring
    _ ≤ ENNReal.ofReal H * volume G ^ (1/p) :=
      by gcongr
    _ = eLpNorm (G.indicator (fun _ : ℝ => H)) (ENNReal.ofReal p) volume := by
      rw [eLpNorm_indicator_const hG (by simp [hp]) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp.le,Real.enorm_eq_ofReal hH.le]
    _ ≤ _ := eLpNorm_mono hpoint
end
end BCI
