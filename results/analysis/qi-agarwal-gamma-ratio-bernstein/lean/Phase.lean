import Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open Set Filter Topology Finset
namespace GammaRatio
noncomputable section

/-- The argument of x+iy for y>0, written without a branch-discontinuous angle. -/
def angle (x y t : ℝ) : ℝ := Real.pi/2 - Real.arctan ((x+t)/y)
lemma angle_pos (x y t : ℝ) : 0<angle x y t := by
  unfold angle; linarith [Real.arctan_lt_pi_div_two ((x+t)/y)]
lemma angle_lt_pi (x y t : ℝ) : angle x y t<Real.pi := by
  unfold angle; linarith [Real.neg_pi_div_two_lt_arctan ((x+t)/y)]
lemma angle_anti (x : ℝ) {y : ℝ} (hy : 0<y) : Antitone (angle x y) := by
  intro u v huv
  unfold angle
  exact sub_le_sub_left (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hy.le)) _

/-- Classical branch of log Gamma, normalized on positive reals. The single-function
imaginary Gauss-product limit follows from the usual Euler/Weierstrass product;
its argument terms are pi/2-arctan((Re z+k)/Im z). -/
structure LogGammaPrior where
  L : ℂ → ℂ
  holo : DifferentiableOn ℂ L Complex.slitPlane
  real_eq : ∀ x:ℝ, 0<x → L x = (Real.log (Real.Gamma x):ℂ)
  gauss_im : ∀ z:ℂ, 0<z.im → Tendsto (fun N:ℕ =>
    z.im * Real.log (N+1:ℝ) - ∑ k ∈ range (N+1), angle z.re z.im k) atTop (𝓝 (L z).im)

def phase (p : LogGammaPrior) (h : ℝ) (z : ℂ) : ℝ := (p.L (z+h)-p.L z).im
def phaseSum (h x y : ℝ) (N : ℕ) : ℝ := ∑ k ∈ range N, (angle x y k - angle x y ((k:ℝ)+h))

lemma phase_limit (p : LogGammaPrior) (h : ℝ) {z : ℂ} (hz : 0<z.im) :
    Tendsto (fun N : ℕ => phaseSum h z.re z.im (N+1)) atTop (𝓝 (phase p h z)) := by
  have ha := p.gauss_im (z+(h:ℂ)) (by simpa using hz)
  have hb := p.gauss_im z hz
  have hlim := ha.sub hb
  change Tendsto _ _ (𝓝 ((p.L (z+(h:ℂ))).im - (p.L z).im)) at hlim
  rw [← Complex.sub_im] at hlim
  unfold phase
  apply hlim.congr'
  filter_upwards with N
  rw [phaseSum,sum_sub_distrib]
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re]
  have hh : (∑ k ∈ range (N+1), angle (z.re+h) z.im k) = ∑ k ∈ range (N+1), angle z.re z.im ((k:ℝ)+h) := by
    apply sum_congr rfl
    intro k hk
    unfold angle
    rw [show z.re+h+(k:ℝ)=z.re+((k:ℝ)+h) by ring]
  rw [hh]
  ring

lemma phaseSum_nonneg {h x y : ℝ} (hh : 0≤h) (hy : 0<y) (N : ℕ) : 0≤phaseSum h x y N := by
  apply sum_nonneg
  intro k hk
  exact sub_nonneg.mpr (angle_anti x hy (by linarith : (k:ℝ)≤(k:ℝ)+h))
lemma phaseSum_mono {h x y : ℝ} (hh : 0≤h) (hy : 0<y) : Monotone (phaseSum h x y) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [phaseSum,phaseSum,sum_range_succ]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (angle_anti x hy (by linarith)))

-- Credit: IV-2158 contributed the all-gap crossing and telescoping mechanism.
lemma telescope (a : ℕ → ℝ) (N m : ℕ) :
    (∑ k ∈ range N, (a k - a (k+m))) =
      (∑ k ∈ range m, a k) - ∑ k ∈ range m, a (N+k) := by
  have eq := sum_range_add a m N
  rw [Nat.add_comm m N, sum_range_add a N m] at eq
  rw [sum_sub_distrib]
  rw [show (fun k => a (k+m)) = (fun k => a (m+k)) from funext (fun k => congrArg a (Nat.add_comm k m))]
  linarith

lemma phaseSum_upper {h x y : ℝ} (hh : 0<h) (hy : 0<y) (N : ℕ) :
    phaseSum h x y N≤(⌈h⌉₊:ℝ)*Real.pi := by
  let m := ⌈h⌉₊
  have hm : h≤(m:ℝ) := Nat.le_ceil h
  calc
    phaseSum h x y N ≤ ∑ k ∈ range N, (angle x y k - angle x y (k+m:ℕ)) := by
      apply sum_le_sum
      intro k hk
      apply sub_le_sub_left
      apply angle_anti x hy
      push_cast
      linarith
    _ = (∑ k ∈ range m, angle x y k) - ∑ k ∈ range m, angle x y (N+k:ℕ) := telescope _ _ _
    _ ≤ ∑ k ∈ range m, angle x y k := sub_le_self _ (sum_nonneg (fun k hk => (angle_pos _ _ _).le))
    _ ≤ (m:ℝ)*Real.pi := by
      calc
        _ ≤ ∑ k ∈ range m, Real.pi := sum_le_sum (fun k hk => (angle_lt_pi _ _ _).le)
        _ = _ := by simp

lemma phase_bounds (p : LogGammaPrior) {h : ℝ} (hh : 0<h) {z : ℂ} (hz : 0<z.im) :
    0≤phase p h z ∧ phase p h z≤(⌈h⌉₊:ℝ)*Real.pi := by
  have hlim := phase_limit p h hz
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall (fun N=>phaseSum_nonneg hh.le hz (N+1))),
    le_of_tendsto_of_tendsto hlim tendsto_const_nhds
      (Eventually.of_forall (fun N=>phaseSum_upper hh hz (N+1)))⟩

lemma phase_lower_sum (p : LogGammaPrior) {h:ℝ} (hh : 0<h) {z:ℂ} (hz : 0<z.im) (m:ℕ) :
    phaseSum h z.re z.im m≤phase p h z := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (phase_limit p h hz)
  filter_upwards [eventually_ge_atTop m] with N hN
  exact phaseSum_mono hh.le hz (show m≤N+1 by omega)

lemma crossing {h : ℝ} (hh : 0<h) : ∃ x : ℝ, ∀ k : ℕ, 0<x+h+k ∧
        (k < ⌈h⌉₊ → x+k<0) ∧ (⌈h⌉₊ ≤ k → 0<x+k) := by
  have lo : h ≤ (⌈h⌉₊ : ℝ) := Nat.le_ceil h
  have hi : (⌈h⌉₊ : ℝ) < h+1 := Nat.ceil_lt_add_one hh.le
  refine ⟨-(h+(⌈h⌉₊:ℝ)-1)/2,fun k=>?_⟩
  have hk : (0:ℝ)≤k := Nat.cast_nonneg k
  refine ⟨by linarith,?_,?_⟩
  · intro hlt
    have hu : (k:ℝ)+1≤(⌈h⌉₊:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · intro hle
    have hu : (⌈h⌉₊:ℝ)≤k := by exact_mod_cast hle
    linarith
end
end GammaRatio
