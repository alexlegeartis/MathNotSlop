import Core
import Mathlib.Tactic
namespace MaximaThreshold
theorem vanish (H : ℝ → ℝ) (c C t : ℝ) (k : ℕ)
    (hc : 1 < c) (hC : C ≤ c^k) (ht : 0 < t)
    (hn : ∀ x, 0 < x → x ≤ t → 0 ≤ H x)
    (hs : ∀ x, 0 < x → x ≤ t → H x ≤ C * H (x/c))
    (ho : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < x → x < δ → H x ≤ ε*x^k) :
    H t = 0 := by
  have cp : 0 < c := by linarith
  apply le_antisymm _ (hn t ht le_rfl)
  by_contra! h
  let ε := H t / (2*t^k)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨δ, hd, small⟩ := ho ε he
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (t/δ) hc
  have bound (j : ℕ) : H (t/c^j) ≤ ε*(t/c^j)^k → H t ≤ ε*t^k := by
    induction j with
    | zero => simp
    | succ i ih =>
      intro hi
      apply ih
      rw [pow_succ, ← div_div] at hi
      have hx : 0 < t/c^i := by positivity
      have hu : t/c^i ≤ t := div_le_self ht.le (one_le_pow₀ hc.le)
      calc
        _ ≤ _ := hs _ hx hu
        _ ≤ c^k * H (t/c^i/c) := mul_le_mul_of_nonneg_right hC
          (hn _ (by positivity) ((div_le_self hx.le hc.le).trans hu))
        _ ≤ c^k * (ε*(t/c^i/c)^k) := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = _ := by rw [div_pow (t/c^i) c]; field_simp
  have hh := bound n (small _ (by positivity)
    ((div_lt_iff₀ (by positivity : 0 < c^n)).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hd).mp hn')))
  have heq : ε*t^k = H t/2 := by unfold ε; field_simp
  linarith
end MaximaThreshold
