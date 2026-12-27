import Hawkins.Thin

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

def Growing (t : ℕ → ℕ) := ∀ᶠ i in atTop, 3 ≤ t i ∧ t i < t (i+1)

lemma Growing.tail {t : ℕ → ℕ} (ht : Growing t) :
    ∃ k : ℕ, StrictMono (fun i => t (i+k)) ∧ ∀ i, 3 ≤ t (i+k) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ht
  refine ⟨k, strictMono_nat_of_lt_succ ?_, fun i => (hk _ (by omega)).1⟩
  intro i
  simpa only [Nat.succ_add] using (hk (i+k) (by omega)).2

lemma Growing.top {t : ℕ → ℕ} (ht : Growing t) : Tendsto t atTop atTop := by
  obtain ⟨k,hk,_⟩ := ht.tail
  exact (tendsto_add_atTop_iff_nat k).mp hk.tendsto_atTop

lemma total_shift (w : ℕ → ℝ) (n k : ℕ) :
    total (fun i => w (i+k)) n = total w (n+k) - total w k := by
  simp only [total]
  rw [Nat.add_comm n k, sum_range_add]
  simp [Nat.add_comm k]

lemma mass_shift (t : ℕ → ℕ) (n k : ℕ) :
    mass (fun i => t (i+k)) n = mass t (n+k) - mass t k :=
  total_shift (fun i => (log (t i))⁻¹) n k

lemma count_shift (t : ℕ → ℕ) (ω : Ω) (n k : ℕ) :
    count (fun i => t (i+k)) ω n = count t ω (n+k) - count t ω k :=
  total_shift (fun i => indicator ω (t i)) n k

/-- A finite exceptional prefix does not affect a divergent count. -/
lemma count_of_mass {t : ℕ → ℕ} (ht : Growing t) {B : ℕ → ℝ}
    (hB : Tendsto B atTop atTop)
    (h : Tendsto (fun n => mass t n / B n) atTop (𝓝 1)) :
    ∀ᵐ ω ∂law, Tendsto (fun n => count t ω n / B n) atTop (𝓝 1) := by
  obtain ⟨k,hm,h₃⟩ := ht.tail
  let u i := t (i+k)
  have hk := hB.comp (tendsto_add_atTop_nat k)
  have hr : Tendsto (fun n => mass u n / B (n+k)) atTop (𝓝 1) := by
    have H := (h.comp (tendsto_add_atTop_nat k)).sub (hk.const_div_atTop (mass t k))
    rw [sub_zero] at H
    simpa only [u, mass_shift, sub_div, Function.comp_apply] using H
  have ha : Tendsto (mass u) atTop atTop := by
    refine (hr.pos_mul_atTop zero_lt_one hk).congr' ?_
    filter_upwards [hk.eventually_ne_atTop 0] with n hn using div_mul_cancel₀ _ hn
  filter_upwards [thin_divergent hm h₃ ha] with ω hw
  rw [← tendsto_add_atTop_iff_nat k]
  have H := (hw.mul hr).add (hk.const_div_atTop (count t ω k))
  rw [one_mul, add_zero] at H
  refine H.congr' ?_
  filter_upwards [ha.eventually_ne_atTop 0] with n hn
  change count u ω n / mass u n * (mass u n / B (n+k)) + count t ω k / B (n+k) = _
  rw [div_mul_div_cancel₀ hn, ← add_div, count_shift, sub_add_cancel]

lemma logScale_top {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n:ℝ) / (c * log n)) atTop atTop := by
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun n : ℕ => c * log n / n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Function.comp_apply, id_eq, ← mul_div_assoc, mul_zero] using hl.const_mul c
    · filter_upwards [eventually_gt_atTop 1] with n hn
      have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
      exact div_pos (mul_pos hc hp) (by positivity)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

lemma polynomial_count_of_log {t : ℕ → ℕ} (ht : Growing t) {d : ℝ} (hd : 0 < d)
    (hl : Tendsto (fun n => log (t n) / log n) atTop (𝓝 d)) :
    ∀ᵐ ω ∂law, Tendsto (fun n => count t ω n / (n / (d * log n))) atTop (𝓝 1) := by
  apply count_of_mass ht (logScale_top hd)
  have hu : Tendsto (fun n => (log (t n))⁻¹ * log n) atTop (𝓝 d⁻¹) := by
    simpa only [inv_div, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm] using hl.inv₀ hd.ne'
  have H := (log_average hu).const_mul d
  rw [mul_inv_cancel₀ hd.ne'] at H
  refine H.congr fun n => ?_
  simp only [mass, total, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma exponential_count_of_log {t : ℕ → ℕ} (ht : Growing t) {c : ℝ} (hc : 0 < c)
    (hl : Tendsto (fun n => log (t n) / n) atTop (𝓝 c)) :
    ∀ᵐ ω ∂law, Tendsto (fun n => count t ω n / (log n / c)) atTop (𝓝 1) := by
  apply count_of_mass ht (log_top.atTop_div_const hc)
  let w (i : ℕ) := ((i+1 : ℕ) : ℝ)⁻¹
  have he (n) : total w n = (harmonic n : ℝ) := by simp [total, w, harmonic]
  have hw : Tendsto (total w) atTop atTop := by
    refine (harmonic_ratio.pos_mul_atTop zero_lt_one log_top).congr' ?_
    filter_upwards [log_top.eventually_ne_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn, he]
  have hu : Tendsto (fun n => ((n+1 : ℕ) : ℝ) / log (t n)) atTop (𝓝 c⁻¹) := by
    have H := (shift_ratio 1).div hl hc.ne'
    rw [one_div] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]
  have H := ((weighted_limit (w := w) (fun n => by unfold w; positivity) hw hu).mul
    harmonic_ratio).mul_const c
  rw [mul_one, inv_mul_cancel₀ hc.ne'] at H
  refine H.congr' ?_
  filter_upwards [hw.eventually_ne_atTop 0] with n hn
  have he' : (fun i : ℕ => ((i+1 : ℕ) : ℝ) / log (t i) * w i) =
      (fun i => (log (t i))⁻¹) := by
    ext i
    unfold w
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
  rw [he', ← he, div_mul_div_cancel₀ hn]
  simp only [mass, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Hawkins
