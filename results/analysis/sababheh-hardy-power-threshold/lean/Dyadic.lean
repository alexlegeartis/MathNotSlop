import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal
namespace HardySupport
variable {b : ℕ → ℝ} {K : ℝ}
theorem mass_top (hb : ∀ j, 0 ≤ b j) (hs : ¬Summable b) (hk : 0 < K) :
    (∑' j, ENNReal.ofReal (K*b j)) = ∞ := by
  by_contra hn
  have hh := (ENNReal.summable_toReal hn).mul_left K⁻¹
  have he (j : ℕ) : K⁻¹ * (ENNReal.ofReal (K*b j)).toReal = b j := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hk.le (hb j)), inv_mul_cancel_left₀ hk.ne']
  exact hs (by simpa only [he] using hh)

theorem dyadic_discrete (hb : ∀ j, 0 ≤ b j) (hs : ¬Summable b) (hk : 0 < K)
    (d : ℕ → ℝ≥0∞)
    (h : ∀ j (k : Fin (2^j)), ENNReal.ofReal (K*b j/(2:ℝ)^j) ≤ d (2^j-1+k.val)) :
    (∑' n, d n) = ∞ := by
  let e : (Σ j : ℕ, Fin (2^j)) → ℕ := fun p => 2^p.1-1+p.2.val
  have sep {i j : ℕ} (hij : i < j) (u : Fin (2^i)) (v : Fin (2^j)) :
      e ⟨i,u⟩ < e ⟨j,v⟩ := by
    have H : (2:ℕ)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) hij
    rw [pow_succ] at H
    have hu := u.isLt
    dsimp [e]
    omega
  have inj : Function.Injective e := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    rcases lt_trichotomy i j with hij|hij|hij
    · exact ((sep hij u v).ne eq).elim
    · subst j
      have hh : u = v := Fin.ext (by dsimp [e] at eq; omega)
      subst v; rfl
    · exact ((sep hij v u).ne eq.symm).elim
  apply top_unique
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective inj d)
  rw [← mass_top hb hs hk, ENNReal.tsum_sigma (β := fun j : ℕ => Fin (2^j))
    (fun j k => d (e ⟨j,k⟩))]
  apply ENNReal.tsum_le_tsum
  intro j
  refine le_trans ?_ (ENNReal.tsum_le_tsum (h j))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : ENNReal.ofReal ((2:ℝ)^j) = ((2^j:ℕ) : ℝ≥0∞) := by
    simp [ENNReal.ofReal_pow]
  rw [← he, ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity : (2:ℝ)^j ≠ 0)]

theorem dyadic_continuous (hb : ∀ j, 0 ≤ b j) (hs : ¬Summable b) (hk : 0 < K)
    (d : ℝ → ℝ≥0∞)
    (h : ∀ j : ℕ, ∀ x ∈ Ico ((2:ℝ)^j) (2^(j+1)), ENNReal.ofReal (K*b j/(2:ℝ)^j) ≤ d x) :
    (∫⁻ x in Ioi (0:ℝ), d x) = ∞ := by
  let S (j : ℕ) := Ico ((2:ℝ)^j) (2^(j+1))
  have sub : (⋃ j, S j) ⊆ Ioi (0:ℝ) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact lt_of_lt_of_le (by positivity : (0:ℝ) < 2^j) hj.1
  have sep {i j : ℕ} (hij : i < j) : Disjoint (S i) (S j) := by
    exact disjoint_left.mpr fun x hi hj => (not_lt_of_ge
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt hij)).trans hj.1)) hi.2
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hne
    exact (lt_or_gt_of_ne hne).elim (fun h => sep h) (fun h => (sep h).symm)
  apply top_unique
  refine le_trans ?_ (lintegral_mono_set sub)
  rw [lintegral_iUnion (fun j => (measurableSet_Ico : MeasurableSet (S j))) hd,
    ← mass_top hb hs hk]
  apply ENNReal.tsum_le_tsum
  intro j
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ico (h j))
  rw [setLIntegral_const, Real.volume_Ico, show (2:ℝ)^(j+1)-2^j = 2^j by ring,
      mul_comm (ENNReal.ofReal _) (ENNReal.ofReal ((2:ℝ)^j)), ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity : (2:ℝ)^j ≠ 0)]
end HardySupport
