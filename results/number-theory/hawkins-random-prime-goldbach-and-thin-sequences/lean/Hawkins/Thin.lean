import Hawkins.Weights
import Hawkins.Goldbach

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

/-- Removing a positive factor tending to one preserves the counting asymptotic. -/
lemma remove_factor {b x A : ℕ → ℝ} (hb : ∀ i, 0 < b i)
    (hx : ∀ i, 0 ≤ x i) (hA : Tendsto A atTop atTop)
    (hl : Tendsto b atTop (𝓝 1))
    (h : Tendsto (fun n => total (fun i => b i * x i) n / A n) atTop (𝓝 1)) :
    Tendsto (fun n => total x n / A n) atTop (𝓝 1) := by
  have ht : Tendsto (total (fun i => b i * x i)) atTop atTop := by
    refine (h.pos_mul_atTop zero_lt_one hA).congr' ?_
    filter_upwards [hA.eventually_ne_atTop 0] with i hi using div_mul_cancel₀ _ hi
  have H := (weighted_limit (fun i => mul_nonneg (hb i).le (hx i)) ht
    (hl.inv₀ one_ne_zero)).mul h
  rw [inv_one, one_mul] at H
  refine H.congr' ?_
  filter_upwards [ht.eventually_ne_atTop 0] with i hi
  rw [div_mul_div_cancel₀ hi, show (fun i => (b i)⁻¹ * (b i * x i)) = x from
    funext fun k => inv_mul_cancel_left₀ (hb k).ne' _]

variable {t : ℕ → ℕ} {w : ℕ → ℝ}

lemma thin_divergent_aux (ht : StrictMono t) (hw : ∀ n, 0 < w n)
    (hl : Tendsto (fun n => w n * log (t n)) atTop (𝓝 1))
    (hW : Tendsto (total w) atTop atTop) :
    ∀ᵐ ω ∂law, Tendsto (fun n => total (fun i => X (t i) ω) n / total w n)
      atTop (𝓝 1) := by
  let a i := w i / (1 + total w (i+1))
  have hw' : ∀ n, 0 ≤ w n := fun n => (hw n).le
  filter_upwards [series_ae ht a (variance_thin ht hw' hl), weighted_mertens ht hl] with ω h hm
  obtain ⟨l,hy⟩ := h
  have hk := kronecker (v := fun i => Z (t i) ω) hw' hW
    (show series t a 0 ω = 0 by simp [series]) (fun i => series_step a i ω) hy
  apply remove_factor (fun i => mul_pos (hw i) (M_pos (t i) ω)) (fun i => X_nonneg (t i) ω)
    hW hm
  have H := hk.add_const 1
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [hW.eventually_ne_atTop 0] with n hn
  have he : total (fun i => w i * Z (t i) ω) n =
      total (fun i => w i * M (t i) ω * X (t i) ω) n - total w n := by
    simp only [total, Z, mul_sub, mul_one, mul_assoc, sum_sub_distrib]
  rw [he]
  field_simp
  ring

lemma thin_finite_aux (ht : StrictMono t) (hw : ∀ n, 0 < w n)
    (hl : Tendsto (fun n => w n * log (t n)) atTop (𝓝 1)) (hs : Summable w) :
    ∀ᵐ ω ∂law, ∀ᶠ n in atTop, X (t n) ω = 0 := by
  let a i := w i / (1 + total w (i+1))
  have hw' : ∀ n, 0 ≤ w n := fun n => (hw n).le
  filter_upwards [series_ae ht a (variance_thin ht hw' hl), weighted_mertens ht hl] with ω h hm
  obtain ⟨l,hy⟩ := h
  have hW : Tendsto (total w) atTop (𝓝 (∑' i, w i)) := hs.hasSum.tendsto_sum_nat
  have hdiff := (hy.comp (tendsto_add_atTop_nat 1)).sub hy
  have hzero : Tendsto (fun n => w n * M (t n) ω * X (t n) ω) atTop (𝓝 0) := by
    have H := (hdiff.mul ((hW.comp (tendsto_add_atTop_nat 1)).const_add 1)).add
      hs.tendsto_atTop_zero
    rw [sub_self, zero_mul, add_zero] at H
    refine H.congr fun i => ?_
    simp only [Function.comp_apply, series_step, a, Z]
    have := total_pos hw' (i+1)
    field_simp
    ring
  filter_upwards [hm.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
    hzero.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i hi hi'
  rcases X_cases (t i) ω with h|h
  · exact h
  · rw [h, mul_one] at hi'
    exact absurd hi' (not_lt.mpr hi.le)

/-- Indicator at an actual integer, zero also at 0 and 1. -/
def indicator (ω : Ω) (p : ℕ) : ℝ := if 2 ≤ p then X (p-2) ω else 0

lemma indicator_one (ω : Ω) (p : ℕ) : indicator ω p = 1 ↔ RandomPrime ω p := by
  by_cases hp : 2 ≤ p
  · rw [indicator, if_pos hp, X_one, Nat.sub_add_cancel hp]
  · simp [indicator, hp, RandomPrime]

def mass (t : ℕ → ℕ) := total (fun i => (log (t i))⁻¹)
def count (t : ℕ → ℕ) (ω : Ω) := total (fun i => indicator ω (t i))

lemma shifted {t : ℕ → ℕ} (ht : StrictMono t) (h₃ : ∀ i, 3 ≤ t i) :
    StrictMono (fun i => t i - 2) ∧ (∀ i, 0 < (log (t i))⁻¹) ∧
    Tendsto (fun i => (log (t i))⁻¹ * log (t i - 2 : ℕ)) atTop (𝓝 1) := by
  have h : StrictMono (fun i => t i - 2) := by
    intro i j hij
    have := ht hij
    have := h₃ i
    dsimp only
    omega
  refine ⟨h, fun i => inv_pos.mpr (Real.log_pos (by exact_mod_cast
    (show 1 < t i from lt_of_lt_of_le (by decide) (h₃ i)))), ?_⟩
  have H := ((log_ratio (tendsto_add_atTop_nat 2) (shift_ratio 2) one_ne_zero).inv₀
    one_ne_zero).comp h.tendsto_atTop
  rw [inv_one] at H
  refine H.congr fun i => ?_
  simp only [Function.comp_apply, Nat.sub_add_cancel (show 2 ≤ t i by have := h₃ i; omega),
    inv_div]
  rw [div_eq_mul_inv, mul_comm]

/-- Theorem 2, divergent case. The sequence is fixed before the null set is taken. -/
theorem thin_divergent (ht : StrictMono t) (h₃ : ∀ i, 3 ≤ t i) (hA : Tendsto (mass t) atTop atTop) :
    ∀ᵐ ω ∂law, Tendsto (fun n => count t ω n / mass t n) atTop (𝓝 1) := by
  obtain ⟨hs,hw,hl⟩ := shifted ht h₃
  have he (i : ℕ) : 2 ≤ t i := by have := h₃ i; omega
  simp only [count, indicator, if_pos (he _)]
  exact thin_divergent_aux hs hw hl hA

/-- Theorem 2, convergent case. Only finitely many of the given integers survive. -/
theorem thin_finite (ht : StrictMono t) (h₃ : ∀ i, 3 ≤ t i)
    (hA : Summable (fun i => (log (t i))⁻¹)) :
    ∀ᵐ ω ∂law, ∀ᶠ i in atTop, ¬ RandomPrime ω (t i) := by
  obtain ⟨hs,hw,hl⟩ := shifted ht h₃
  filter_upwards [thin_finite_aux hs hw hl hA] with ω h
  filter_upwards [h] with i hi
  have he : 2 ≤ t i := by have := h₃ i; omega
  simp [← indicator_one, indicator, he, hi]

end Hawkins
