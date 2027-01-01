import Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart.Example
noncomputable section

abbrev E := Lp ℝ 1 μ
abbrev B := Densities μ 1
abbrev Pairing := Duality μ 1 ∞

instance : NullSingletonClass μ := by unfold μ; infer_instance

def A (P : Pairing) (r : ℝ) : E →L[ℝ] ℝ := P.iso (H r)

theorem A_integral (P : Pairing) (r : ℝ) (f : E) :
    A P r f = ∫ x, h r x * f x ∂μ := by
  rw [A, P.eval]
  apply integral_congr_ae
  filter_upwards [H_ae r] with x hx
  rw [hx]

theorem integrable_hmul (r : ℝ) (f : E) :
    Integrable (fun x => h r x * f x) μ :=
  (dens_integrable μ 1 f).bdd_mul (h_meas r).aestronglyMeasurable
    (Eventually.of_forall (h_bound r))

theorem A_cont (P : Pairing) (f : E) : Continuous (fun r => A P r f) := by
  rw [continuous_iff_continuousAt]
  intro r
  simp only [A_integral]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => (3+|r|)*‖f x‖)
  · exact .of_forall fun s => (integrable_hmul s f).aestronglyMeasurable
  · have hnear : ∀ᶠ s in 𝓝 r, |s-r| < 1 := by
      filter_upwards [Metric.ball_mem_nhds r (show 0 < (1:ℝ) by norm_num)] with s hs
      exact (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    filter_upwards [hnear] with s hs
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have htt := h_bound s x
    have hab : |s| ≤ |s-r| + |r| := by
      simpa only [sub_add_cancel] using abs_add_le (s-r) r
    linarith
  · exact (dens_integrable μ 1 f).norm.const_mul _
  · filter_upwards [μ.ae_ne r] with x hx
    by_cases hxr : x < r
    · have hce : (fun s : ℝ => (g x - s - 1) * f x) =ᶠ[𝓝 r] fun s => h s x * f x := by
        filter_upwards [Ioi_mem_nhds hxr] with s hs
        have hs' : x < s := hs
        rw [h, if_pos hs']
      apply Tendsto.congr' hce
      rw [h, if_pos hxr]
      exact (((continuous_const.sub continuous_id).sub continuous_const).mul continuous_const).continuousAt
    · have hrx : r < x := lt_of_le_of_ne (le_of_not_gt hxr) (Ne.symm hx)
      have hce : (fun s : ℝ => (g x - s - 0) * f x) =ᶠ[𝓝 r] fun s => h s x * f x := by
        filter_upwards [Iio_mem_nhds hrx] with s hs
        have hs' : s < x := hs
        rw [h, if_neg (not_lt_of_ge hs'.le)]
      apply Tendsto.congr' hce
      rw [h, if_neg hxr]
      exact (((continuous_const.sub continuous_id).sub continuous_const).mul continuous_const).continuousAt

theorem h_decrease (r s x : ℝ) (hrs : r ≤ s) : h s x + (s-r) ≤ h r x := by
  unfold h
  by_cases hr : x < r
  · simp [hr, hr.trans_le hrs]
    linarith
  · by_cases hs : x < s <;> simp [hr,hs] <;> linarith

theorem A_decrease (P : Pairing) {f : E} (hf : f ∈ B) {r s : ℝ} (hrs : r ≤ s) :
    A P s f + (s-r) ≤ A P r f := by
  rcases hf with ⟨hf0,hf1,hfb⟩
  rw [A_integral, A_integral]
  have hi := integrable_hmul s f
  have hc := (dens_integrable μ 1 f).const_mul (s-r)
  have heq : A P s f + (s-r) =
      ∫ x, h s x * f x + (s-r)*f x ∂μ := by
    rw [A_integral, integral_add hi hc, integral_const_mul, hf1, mul_one]
  rw [← A_integral P s f, heq]
  apply integral_mono_ae (hi.add hc) (integrable_hmul r f)
  filter_upwards [hf0] with x hx
  change h s x * f x + (s-r)*f x ≤ h r x * f x
  nlinarith [mul_le_mul_of_nonneg_right (h_decrease r s x hrs) hx]

theorem A_lower (P : Pairing) {f : E} (hf : f ∈ B) (r c : ℝ)
    (hc : ∀ᵐ x ∂μ, c ≤ h r x) : c ≤ A P r f := by
  rcases hf with ⟨hf0,hf1,hfb⟩
  have hi := (dens_integrable μ 1 f).const_mul c
  have he : c = ∫ x, c*f x ∂μ := by rw [integral_const_mul, hf1, mul_one]
  rw [he, A_integral]
  apply integral_mono_ae hi (integrable_hmul r f)
  filter_upwards [hc,hf0] with x hx hy
  exact mul_le_mul_of_nonneg_right hx hy

theorem A_upper (P : Pairing) {f : E} (hf : f ∈ B) (r c : ℝ)
    (hc : ∀ᵐ x ∂μ, h r x ≤ c) : A P r f ≤ c := by
  rcases hf with ⟨hf0,hf1,hfb⟩
  have hi := (dens_integrable μ 1 f).const_mul c
  have he : c = ∫ x, c*f x ∂μ := by rw [integral_const_mul, hf1, mul_one]
  rw [he, A_integral]
  apply integral_mono_ae (integrable_hmul r f) hi
  filter_upwards [hc,hf0] with x hx hy
  exact mul_le_mul_of_nonneg_right hx hy

theorem lower_endpoint (P : Pairing) {f : E} (hf : f ∈ B) :
    0 ≤ A P (-1) f := by
  apply A_lower P hf
  filter_upwards [(ae_restrict_mem measurableSet_Icc : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)] with x hx
  have hnot : ¬ x < -1 := by linarith [hx.1]
  unfold h g
  rw [if_neg hnot]
  split <;> norm_num

theorem upper_endpoint (P : Pairing) {f : E} (hf : f ∈ B) :
    A P 1 f ≤ -1 := by
  apply A_upper P hf
  filter_upwards [(ae_restrict_mem measurableSet_Icc : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1), μ.ae_ne 1] with x hx hx'
  have hlt : x < 1 := lt_of_le_of_ne hx.2 hx'
  unfold h g
  rw [if_pos hlt]
  split <;> norm_num

theorem exists_root (P : Pairing) {f : E} (hf : f ∈ B) :
    ∃ r : ℝ, r ∈ Ico (-1) 1 ∧ A P r f = 0 := by
  have hlo := lower_endpoint P hf
  have hhi := upper_endpoint P hf
  have hv : (0:ℝ) ∈ Icc (A P 1 f) (A P (-1) f) := ⟨by linarith,hlo⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (show (-1:ℝ) ≤ 1 by norm_num)
    (A_cont P f).continuousOn hv
  refine ⟨r, ⟨hr.1, ?_⟩, he⟩
  apply lt_of_le_of_ne hr.2
  intro h
  subst r
  linarith

def Gamma (P : Pairing) (f : E) : ℝ := by
  classical
  exact if hf : f ∈ B then Classical.choose (exists_root P hf) else 0
theorem Gamma_spec (P : Pairing) {f : E} (hf : f ∈ B) :
    Gamma P f ∈ Ico (-1) 1 ∧ A P (Gamma P f) f = 0 := by
  simp only [Gamma, dif_pos hf]
  exact Classical.choose_spec (exists_root P hf)

theorem orient_pos (P : Pairing) {f : E} (hf : f ∈ B) (r : ℝ) :
    0 < A P r f ↔ r < Gamma P f := by
  have hz := (Gamma_spec P hf).2
  constructor
  · intro h
    by_contra! h'
    have hdec := A_decrease P hf h'
    linarith
  · intro h
    have hdec := A_decrease P hf h.le
    linarith

theorem orient_neg (P : Pairing) {f : E} (hf : f ∈ B) (r : ℝ) :
    A P r f < 0 ↔ Gamma P f < r := by
  have hz := (Gamma_spec P hf).2
  constructor
  · intro h
    by_contra! h'
    have hdec := A_decrease P hf h'
    linarith
  · intro h
    have hdec := A_decrease P hf h.le
    linarith

theorem orient_zero (P : Pairing) {f : E} (hf : f ∈ B) (r : ℝ) :
    A P r f = 0 ↔ Gamma P f = r := by
  constructor
  · intro h
    rcases lt_trichotomy (Gamma P f) r with hh|hh|hh
    · linarith [(orient_neg P hf r).2 hh]
    · exact hh
    · linarith [(orient_pos P hf r).2 hh]
  · intro h
    rw [← h]
    exact (Gamma_spec P hf).2

theorem Gamma_lip (P : Pairing) {f f' : E} (hf : f ∈ B) (hf' : f' ∈ B) :
    |Gamma P f - Gamma P f'| ≤ 3 * ‖f-f'‖ := by
  wlog hle : Gamma P f ≤ Gamma P f' generalizing f f'
  · rw [abs_sub_comm, norm_sub_rev]
    exact this hf' hf (le_of_not_ge hle)
  let r := Gamma P f
  let s := Gamma P f'
  have hr := (Gamma_spec P hf)
  have hs := (Gamma_spec P hf')
  have hd := A_decrease P hf' hle
  have hnr : ‖H r‖ ≤ 3 := by
    have ha : |r| ≤ 1 := abs_le.mpr ⟨hr.1.1,hr.1.2.le⟩
    have hb : ∀ᵐ x ∂μ, ‖H r x‖ ≤ 3 := by
      filter_upwards [H_ae r] with x hx
      rw [hx]
      linarith [h_bound r x]
    simpa using Lp.norm_le_of_ae_bound (show 0 ≤ (3:ℝ) by norm_num) hb
  have hab : A P r f' = A P r (f'-f) := by rw [map_sub, hr.2, sub_zero]
  have hnormA : ‖A P r‖ = ‖H r‖ := P.iso.norm_map _
  have hn := (A P r).le_opNorm (f'-f)
  rw [← hab, hnormA] at hn
  rw [abs_of_nonpos (sub_nonpos.mpr hle), ← norm_sub_rev f' f]
  have hn' := mul_le_mul_of_nonneg_right hnr (norm_nonneg (f'-f))
  rw [Real.norm_eq_abs] at hn
  dsimp [r] at hn hn' ⊢
  linarith [le_abs_self (A P (Gamma P f) f'), hs.2]

theorem Gamma_cont (P : Pairing) : ContinuousOn (Gamma P) B := by
  intro f hf
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε/3, by positivity, ?_⟩
  intro x hx hdist
  rw [dist_eq_norm] at hdist
  rw [Real.dist_eq]
  linarith [Gamma_lip P hx hf]

theorem convex_level (P : Pairing) (r : ℝ) : Convex ℝ {f ∈ B | Gamma P f = r} := by
  intro f hf g hg a b ha hb hab
  have hf' := hf.1
  have hg' := hg.1
  have hy : a • f+b • g ∈ B := dens_convex μ 1 hf' hg' ha hb hab
  refine ⟨hy,(orient_zero P hy r).1 ?_⟩
  rw [map_add, map_smul, map_smul, (orient_zero P hf' r).2 hf.2,
    (orient_zero P hg' r).2 hg.2]
  simp

end
end Steinwart.Example
