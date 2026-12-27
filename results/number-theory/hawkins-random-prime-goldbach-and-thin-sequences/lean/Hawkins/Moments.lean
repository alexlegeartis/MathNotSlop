import Hawkins.Model

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

/-- Reciprocal weighting gives mean one even though the hits are dependent. -/
def Z (n : ℕ) (ω : Ω) := M n ω * X n ω - 1

lemma Z_known (n : ℕ) : Known (n+1) (Z n) :=
  (((M_known n).mono n.le_succ).mul (X_known n)).sub (known_const _ 1)

lemma cond_Z (n : ℕ) : law[Z n | hist n] =ᵐ[law] 0 := by
  have hi : Integrable (M n * X n) law :=
    (((M_known n).mono n.le_succ).mul (X_known n)).int
  have ho : Integrable (1 : Ω → ℝ) law := integrable_const _
  refine (condExp_sub hi ho (hist n)).trans ?_
  rw [condExp_of_stronglyMeasurable (hist.le n) (show StronglyMeasurable[hist n] (1 : Ω → ℝ)
    from stronglyMeasurable_const) ho]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (M_known n).meas.stronglyMeasurable
    hi (X_known n).int, cond_X n] with ω h h'
  simp [h, h', (M_pos n ω).ne']

lemma cond_mul_Z {n : ℕ} {f : Ω → ℝ} (hf : Known n f) :
    law[f * Z n | hist n] =ᵐ[law] 0 := by
  have hi : Integrable (f * Z n) law := ((hf.mono n.le_succ).mul (Z_known n)).int
  refine (condExp_mul_of_stronglyMeasurable_left hf.meas.stronglyMeasurable hi
    (Z_known n).int).trans ?_
  filter_upwards [cond_Z n] with ω h
  simp [h]

lemma orthogonal {n : ℕ} {f : Ω → ℝ} (hf : Known n f) :
    ∫ ω, f ω * Z n ω ∂law = 0 := by
  rw [← integral_condExp (hist.le n)]
  exact (integral_congr_ae (cond_mul_Z hf)).trans (by simp)

lemma mean_M (n : ℕ) : ∫ ω, M n ω ∂law = 1 + (harmonic n : ℝ) := by
  induction n with
  | zero => simp [M, past]
  | succ n ih =>
    let a : ℝ := (n+1 : ℝ)⁻¹
    have he (ω : Ω) : M (n+1) ω = M n ω + a + a * Z n ω := by
      rw [M_step]; unfold Z a; ring
    simp_rw [he]
    rw [integral_add ((M_known n).add (known_const n a)).int
        ((known_const (n+1) a).mul (Z_known n)).int,
        orthogonal (known_const n a), integral_add (M_known n).int (integrable_const _),
        ih, harmonic_succ]
    simp [a, add_assoc]

lemma second_Z (n : ℕ) : ∫ ω, (Z n ω)^2 ∂law = (harmonic n : ℝ) := by
  have he (ω : Ω) : Z n ω ^ 2 = M n ω - 1 + (M n ω - 2) * Z n ω := by
    unfold Z
    rcases X_cases n ω with h|h <;> rw [h] <;> ring
  simp_rw [he]
  have hf := (M_known n).sub (known_const n 2)
  rw [integral_add ((M_known n).sub (known_const n 1)).int
    ((hf.mono n.le_succ).mul (Z_known n)).int, orthogonal hf,
    integral_sub (M_known n).int (integrable_const _), mean_M]
  simp

lemma harmonic_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [← second_Z]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Orthogonality removes the cross term against every past observable. -/
lemma second_step {n : ℕ} {f g : Ω → ℝ} (hf : Known n f) (hg : Known n g) :
    (∫ ω, (f ω + g ω * Z n ω)^2 ∂law) =
      (∫ ω, f ω ^ 2 ∂law) + ∫ ω, (g ω * Z n ω)^2 ∂law := by
  have he (ω : Ω) : (f ω + g ω * Z n ω)^2 =
      (f ω ^ 2 + (g ω * Z n ω)^2) + (2 * f ω * g ω) * Z n ω := by ring
  have h := ((known_const n 2).mul hf).mul hg
  have hi := (((hg.mono n.le_succ).mul (Z_known n)).pow 2).int
  simp_rw [he]
  rw [integral_add (((hf.pow 2).mono n.le_succ).add (((hg.mono n.le_succ).mul (Z_known n)).pow 2)).int ((h.mono n.le_succ).mul (Z_known n)).int,
      orthogonal h, add_zero, integral_add (hf.pow 2).int hi]

def series (t : ℕ → ℕ) (a : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ range n, a i * Z (t i) ω

variable {t : ℕ → ℕ} (ht : StrictMono t) (a : ℕ → ℝ)

lemma series_step (n : ℕ) (ω : Ω) :
    series t a (n+1) ω = series t a n ω + a n * Z (t n) ω := sum_range_succ _ _

include ht

lemma series_known (n : ℕ) : Known (t n) (series t a n) := by
  intro ω η h
  refine sum_congr rfl fun i hi => congrArg (a i * ·) ?_
  exact ((Z_known (t i)).mono (ht (mem_range.mp hi))) h

lemma second_series (n : ℕ) :
    (∫ ω, series t a n ω ^ 2 ∂law) =
      ∑ i ∈ range n, (a i)^2 * (harmonic (t i) : ℝ) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    simp_rw [series_step]
    rw [second_step (series_known ht a n) (known_const (t n) (a n)), ih, sum_range_succ]
    simp_rw [mul_pow, integral_const_mul, second_Z]

/-- Square-summable weighted innovations converge on any fixed subsequence. -/
theorem series_ae
    (hs : Summable (fun i => (a i)^2 * (harmonic (t i) : ℝ))) :
    ∀ᵐ ω ∂law, ∃ c, Tendsto (fun n => series t a n ω) atTop (𝓝 c) := by
  let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun n => hist (t n), fun _ _ h => hist.mono (ht.monotone h), fun n => hist.le _⟩
  have hm : Martingale (series t a) F law := by
    apply martingale_of_condExp_sub_eq_zero_nat
      (fun n => (series_known ht a n).meas.stronglyMeasurable) (fun n => (series_known ht a n).int)
    intro n
    have he : series t a (n+1) - series t a n = (fun _ => a n) * Z (t n) := by
      ext ω; simp [series_step]
    rw [he]
    exact cond_mul_Z (known_const (t n) (a n))
  let C := ∑' i, (a i)^2 * (harmonic (t i) : ℝ)
  apply hm.submartingale.exists_ae_tendsto_of_bdd (R := (1+C).toNNReal)
  intro n
  have h := series_known ht a n
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm h.int,
      ENNReal.ofReal_le_coe]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  have hi := (h.pow 2).int
  calc
    _ ≤ ∫ ω, 1 + series t a n ω ^ 2 ∂law := by
      refine integral_mono h.int.norm ((integrable_const _).add hi) (fun ω => ?_)
      change ‖series t a n ω‖ ≤ 1 + series t a n ω ^ 2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (series t a n ω + 1), sq_nonneg (series t a n ω - 1)]
    _ ≤ 1 + C := by
      rw [integral_add (integrable_const _) hi, second_series ht]
      simp only [integral_const, probReal_univ, one_smul]
      exact add_le_add_right (hs.sum_le_tsum _ fun i _ =>
        mul_nonneg (sq_nonneg _) (harmonic_nonneg _)) _

end Hawkins
