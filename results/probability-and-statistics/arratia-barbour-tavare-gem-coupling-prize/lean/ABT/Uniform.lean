import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One uniform and its exact decomposition into an integer and a fractional part. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

abbrev U := Ico (0 : ℝ) 1
instance : MeasureSpace U := Measure.Subtype.measureSpace
abbrev Box := U × U

instance : IsProbabilityMeasure (volume : Measure U) := by
  constructor
  rw [← volume_image_subtype_coe measurableSet_Ico, Set.image_univ, Subtype.range_coe]
  simp

lemma lo (u : U) : 0 ≤ (u : ℝ) := u.property.1
lemma hi (u : U) : (u : ℝ) < 1 := u.property.2
lemma top (u : U) : (u : ℝ) ≤ 1 := (hi u).le

lemma bounded {α : Type*} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {f : α → ℝ} (hf : Measurable f) (c : ℝ) (hc : ∀ x, |f x| ≤ c) :
    Integrable f :=
  (integrable_const c).mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs] using hc x)

lemma intU (f : ℝ → ℝ) : (∫ u : U, f u) = ∫ t in (0 : ℝ)..1, f t := by
  rw [integral_subtype measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

lemma meanU : (∫ u : U, (u : ℝ)) = 1/2 := by
  rw [intU (fun x ↦ x), integral_id]
  norm_num

lemma integrableU : Integrable (fun u : U ↦ (u : ℝ)) := by
  exact bounded measurable_subtype_coe 1 fun u ↦ by rw [abs_of_nonneg (lo u)]; exact top u

def step (m : ℕ) (u : U) : ℕ := ⌊(m : ℝ) * u⌋₊
def q (m : ℕ) (u : U) : ℝ := (m : ℝ) * u - step m u
def err (m : ℕ) (e : ℝ) (u : U) := e * (u : ℝ) + q m u

@[fun_prop] lemma meas_step {α : Type*} [MeasurableSpace α] {m : α → ℕ} {u : α → U}
    (hm : Measurable m) (hu : Measurable u) : Measurable (fun x ↦ step (m x) (u x)) := by
  unfold step; fun_prop

@[fun_prop] lemma meas_q {α : Type*} [MeasurableSpace α] {m : α → ℕ} {u : α → U}
    (hm : Measurable m) (hu : Measurable u) : Measurable (fun x ↦ q (m x) (u x)) := by
  unfold q; fun_prop

@[fun_prop] lemma meas_err {α : Type*} [MeasurableSpace α] {m : α → ℕ} {e : α → ℝ} {u : α → U}
    (hm : Measurable m) (he : Measurable e) (hu : Measurable u) :
    Measurable (fun x ↦ err (m x) (e x) (u x)) := by
  unfold err; fun_prop

@[simp] lemma step_zero (u : U) : step 0 u = 0 := by simp [step]
@[simp] lemma q_zero (u : U) : q 0 u = 0 := by simp [q]

lemma step_lt {m : ℕ} (hm : 0 < m) (u : U) : step m u < m := by
  rw [step, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (lo u))]
  exact mul_lt_of_lt_one_right (by positivity) (hi u)

lemma step_le (m : ℕ) (u : U) : step m u ≤ m := by
  by_cases h : m = 0
  · simp [h]
  exact (step_lt (Nat.pos_of_ne_zero h) u).le

lemma q_lo (m : ℕ) (u : U) : 0 ≤ q m u :=
  sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (lo u)))

lemma q_hi (m : ℕ) (u : U) : q m u < 1 :=
  sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)

lemma elo {m : ℕ} {e : ℝ} (he : 0 ≤ e) (u : U) : 0 ≤ err m e u :=
  add_nonneg (mul_nonneg he (lo u)) (q_lo m u)

lemma ehi (m : ℕ) {e : ℝ} (he : 0 ≤ e) (u : U) : err m e u ≤ e + 1 :=
  add_le_add (mul_le_of_le_one_right he (top u)) (q_hi m u).le

lemma resid (m : ℕ) (e : ℝ) (u : U) :
    (step m u : ℝ) + err m e u = (m + e) * (u : ℝ) := by
  unfold err q; ring

def cut (x : ℝ) : U := if h : x ∈ U then ⟨x, h⟩ else ⟨0, by simp⟩

@[simp] lemma cut_val (u : U) : cut u = u := by simp [cut, u.property]
@[fun_prop] lemma measurable_cut : Measurable cut := by
  apply Measurable.subtype_mk
  have eq : (fun x ↦ (cut x : ℝ)) = U.indicator id := by
    ext x; by_cases h : x ∈ U <;> simp [cut, Set.indicator, h]
  change Measurable (fun x ↦ (cut x : ℝ))
  rw [eq]
  exact measurable_id.indicator measurableSet_Ico

def mix (m k : ℕ) (v : U) := cut ((k + (v : ℝ)) / m)

lemma mix_val {m k : ℕ} (h : k < m) (v : U) :
    (mix m k v : ℝ) = (k + (v : ℝ))/m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt h
  have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
  have a : ((k : ℝ) + v) / m ∈ U :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (lo v)) hm.le,
     (div_lt_one hm).2 (by linarith [hi v])⟩
  simp [mix, cut, a]

lemma unmix {m k : ℕ} (h : k < m) (v : U) :
    step m (mix m k v) = k ∧ q m (mix m k v) = (v : ℝ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt h
  have eq : m * (mix m k v : ℝ) = k + (v : ℝ) := by
    rw [mix_val h]; field_simp
  have hs : step m (mix m k v) = k := by
    rw [step, eq, Nat.floor_eq_iff (by linarith [lo v])]
    constructor <;> linarith [lo v, hi v]
  exact ⟨hs, by rw [q, hs, eq]; ring⟩

/-- Uniform disintegration. Each slab has weight 1/m and its coordinate is uniform. -/
lemma splitU {m : ℕ} (hm : 0 < m) {f : U → ℝ} (hf : Integrable f) :
    (∫ u, f u) = (∑ k ∈ range m, ∫ v, f (mix m k v)) / m := by
  let F := fun x ↦ f (cut x)
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hiF : IntegrableOn F U := by
    unfold IntegrableOn
    rw [← (MeasurableSet.map_coe_volume measurableSet_Ico : volume.map ((↑) : U → ℝ) = _)]
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ico).integrable_map_iff]
    simpa [Function.comp_def, F] using hf
  have hh := intervalIntegral.sum_integral_adjacent_intervals
    (f := F) (μ := volume) (a := fun i ↦ (i : ℝ) / m) (n := m) (by
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hp.le)]
      rw [integrableOn_Icc_iff_integrableOn_Ico]
      apply hiF.mono_set
      exact Ico_subset_Ico (by positivity) ((div_le_one hp).2 (by push_cast; exact hk')))
  simp only [Nat.cast_zero, zero_div, div_self hp.ne', Nat.cast_add, Nat.cast_one] at hh
  calc
    (∫ u, f u) = ∫ x in (0 : ℝ)..1, F x := by rw [← intU]; simp [F]
    _ = _ := by
      rw [← hh, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have eq := intervalIntegral.inv_smul_integral_comp_add_div F
        (a := 0) (b := 1) (m : ℝ) (k / (m : ℝ))
      rw [← intU, zero_div, add_zero, ← add_div, smul_eq_mul, inv_mul_eq_div] at eq
      rw [← eq]
      simp [mix, F, add_div]

lemma int_err (m : ℕ) (e : ℝ) : Integrable (err m e) := by
  have iq : Integrable (q m) := bounded (by fun_prop) 1 fun u ↦ by
    rw [abs_of_nonneg (q_lo _ _)]; exact (q_hi _ _).le
  exact (integrableU.const_mul _).add iq

lemma mean_err (m : ℕ) (e : ℝ) : (∫ u, err m e u) ≤ e/2 + 1/2 := by
  have iq : Integrable (q m) := bounded (by fun_prop) 1 fun u ↦ by
    rw [abs_of_nonneg (q_lo _ _)]; exact (q_hi _ _).le
  unfold err
  rw [integral_add (integrableU.const_mul _) iq, integral_const_mul, meanU]
  by_cases hm : 0 < m
  · rw [splitU hm iq, Finset.sum_congr (s₂ := range m) (g := fun _ ↦ (1:ℝ)/2)
      rfl (by intro k hk; simp_rw [(unmix (mem_range.mp hk) _).2]; exact meanU)]
    rw [Finset.sum_const, card_range, nsmul_eq_mul]; apply le_of_eq; field_simp
  · simp [Nat.eq_zero_of_not_pos hm]; linarith

def H (m : ℕ) : ℝ := harmonic m
@[simp] lemma H_zero : H 0 = 0 := by simp [H]
lemma H_succ (m : ℕ) : H (m+1) = H m + ((m : ℝ) + 1)⁻¹ := by simp [H, harmonic_succ]
lemma H_mono : Monotone H := monotone_nat_of_le_succ fun n ↦ by rw [H_succ]; simp; positivity
lemma H_nn (m : ℕ) : 0 ≤ H m := H_zero ▸ H_mono (Nat.zero_le m)

lemma sum_H (m : ℕ) : (∑ i ∈ range m, H i) = m * (H m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, H_succ, Nat.cast_succ]
    field_simp
    ring

lemma int_H (m : ℕ) : Integrable (fun u ↦ H (step m u)) :=
  bounded (by exact (measurable_of_countable H).comp (meas_step (m := fun _ : U ↦ m) measurable_const measurable_id)) (H m)
    fun u ↦ by rw [abs_of_nonneg (H_nn _)]; exact H_mono (step_le m u)

lemma mean_H {m : ℕ} (hm : 0 < m) : (∫ u, H (step m u)) = H m - 1 := by
  rw [splitU hm (int_H m)]
  have eq : ∀ k ∈ range m, (∫ v, H (step m (mix m k v))) = H k := by
    intro k hk
    simp_rw [(unmix (mem_range.mp hk) _).1]
    simp
  rw [Finset.sum_congr rfl eq, sum_H]; field_simp

lemma drift (m : ℕ) : H m - 1 ≤ ∫ u, H (step m u) := by
  by_cases hm : 0 < m
  · exact (mean_H hm).ge
  · simp [Nat.eq_zero_of_not_pos hm]

def band (m k : ℕ) (a b : ℝ) : Set U :=
  {u | step m u = k ∧ q m u ∈ Ico a b}

lemma meas_band (m k : ℕ) (a b : ℝ) : MeasurableSet (band m k a b) :=
  (measurableSet_eq_fun (by fun_prop) measurable_const).inter ((meas_q
    measurable_const measurable_id) measurableSet_Ico)

lemma mass_band {m k : ℕ} (hk : k < m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : volume.real (band m k a b) = (b - a) / m := by
  have hm := Nat.zero_lt_of_lt hk
  have eq : volume.real (band m k a b) =
      ∫ u, (band m k a b).indicator (fun _ ↦ (1:ℝ)) u := by
    rw [integral_indicator (meas_band ..), setIntegral_const, smul_eq_mul, mul_one]
  rw [eq, splitU hm ((integrable_const _).indicator (meas_band ..)), sum_eq_single_of_mem k
    (mem_range.mpr hk)]
  · have e : (fun v ↦ (band m k a b).indicator (fun _ ↦ (1:ℝ)) (mix m k v)) =
        ((↑) ⁻¹' Ico a b : Set U).indicator (fun _ ↦ (1:ℝ)) := by
      ext v
      simp [Set.indicator, band, (unmix hk v).1, (unmix hk v).2]
    change (∫ v, (band m k a b).indicator (fun _ ↦ (1:ℝ)) (mix m k v)) / m = _
    rw [e, integral_indicator (measurable_subtype_coe measurableSet_Ico), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, volume_preimage_coe measurableSet_Ico.nullMeasurableSet
        measurableSet_Ico, inter_eq_left.mpr (Ico_subset_Ico ha hb), Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · intro j hj hne
    simp [Set.indicator, band, (unmix (mem_range.mp hj) _).1, hne]

end ABT
