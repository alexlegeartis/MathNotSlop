import Basic
import Mathlib.Tactic.NoncommRing

namespace NearIdentity
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The quadratic remainder does not require differentiating the group action. -/
theorem power_error (a : A) (ha : ‖a‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - 1‖ ≤ (m : ℝ) * ‖a - 1‖ ∧
    ‖a ^ m - 1 - (m : ℝ) • (a - 1)‖ ≤ ((m : ℝ) * ‖a - 1‖)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    constructor
    · rw [show a ^ (m+1) - 1 = (a ^ m - 1) * a + (a - 1) by
            rw [pow_succ]; noncomm_ring]
      refine (norm_add_le _ _).trans ?_
      have h := (norm_mul_le (a^m - 1) a).trans
        (mul_le_of_le_one_right (norm_nonneg _) ha)
      linarith [ih.1]
    · rw [add_smul, one_smul,
          show a^(m+1) - 1 - ((m : ℝ) • (a - 1) + (a - 1)) =
            (a^m - 1 - (m : ℝ) • (a - 1)) + (a^m - 1) * (a - 1) by
              rw [pow_succ]; noncomm_ring]
      refine (norm_add_le _ _).trans ?_
      have h := (norm_mul_le (a^m - 1) (a - 1)).trans
        (mul_le_mul_of_nonneg_right ih.1 (norm_nonneg _))
      linarith [ih.2, sq_nonneg ‖a - 1‖,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg ‖a - 1‖)]
end NearIdentity

open Filter Topology
namespace NearIdentity
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem compact_step {O : Set A} (hc : IsCompact O)
    {p : A → ℝ} (hp : Continuous p)
    {b d : ℕ → A} {D : A} {u : ℕ → ℝ} {t : ℝ}
    (hb : ∀ n, b n ∈ O) (hz : Tendsto (fun n => p (b n)) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 D)) (hu : Tendsto u atTop (𝓝 t))
    (herr : ∀ n, ‖b n - 1 - u n • d n‖ ≤ (u n)^2) :
    ∃ B ∈ O, p B = 0 ∧ ‖B - 1 - t • D‖ ≤ t^2 := by
  obtain ⟨B, hB, f, hf, hlim⟩ := hc.tendsto_subseq hb
  have hpB : Tendsto (fun n => p (b (f n))) atTop (𝓝 (p B)) :=
    hp.continuousAt.tendsto.comp hlim
  have hu' := hu.comp hf.tendsto_atTop
  have hd' := hd.comp hf.tendsto_atTop
  exact ⟨B, hB, tendsto_nhds_unique hpB (hz.comp hf.tendsto_atTop),
    le_of_tendsto_of_tendsto ((hlim.sub tendsto_const_nhds).sub (hu'.smul hd')).norm
      (hu'.pow 2) (Eventually.of_forall fun n => herr (f n))⟩

theorem closer {G : Set A} {a D d : A} {t : ℝ}
    (ht : 0 < t) (hs : t < 1/3) (ha : a - 1 = t • d)
    (hd : ‖d - D‖ < 1/3)
    (h : ∃ B ∈ G, ‖B - 1 - t • D‖ ≤ t^2) :
    ∃ B ∈ G, ‖a - B‖ < t := by
  obtain ⟨B,hB,he⟩ := h
  refine ⟨B,hB,?_⟩
  rw [show a - B = t • (d - D) - (B - 1 - t • D) by
        rw [smul_sub, ← ha]; abel]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith [mul_lt_mul_of_pos_left hd ht, mul_lt_mul_of_pos_left hs ht]
end NearIdentity
open Filter Topology
namespace NearIdentity

theorem scale_floor {δ : ℕ → ℝ} (pos : ∀ n, 0 < δ n)
    (lim : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (⌊t / δ n⌋₊ : ℝ) * δ n) atTop (𝓝 t) := by
  have lower : Tendsto (fun n => t - δ n) atTop (𝓝 t) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).sub lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds ?_ ?_
  · intro n
    have h := (div_lt_iff₀ (pos n)).mp (Nat.lt_floor_add_one (t / δ n))
    dsimp
    linarith
  · intro n
    exact (le_div_iff₀ (pos n)).mp (Nat.floor_le (div_nonneg ht (pos n).le))

theorem vanish_cost {δ p q : ℕ → ℝ} (pos : ∀ n, 0 < δ n)
    (lim : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t)
    (small : Tendsto (fun n => p n / δ n) atTop (𝓝 0))
    (lo : ∀ n, 0 ≤ q n)
    (hi : ∀ n, q n ≤ (⌊t / δ n⌋₊ : ℝ) * p n) :
    Tendsto q atTop (𝓝 0) := by
  have bound := (scale_floor pos lim ht).mul small
  rw [mul_zero] at bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound lo ?_
  intro n
  refine (hi n).trans_eq ?_
  dsimp
  have hn := (pos n).ne'
  field_simp
end NearIdentity
