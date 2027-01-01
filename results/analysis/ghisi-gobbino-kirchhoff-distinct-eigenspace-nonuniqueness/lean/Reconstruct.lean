import Clamp
import PowerGap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
open Set
namespace Departure
theorem reconstruct {S : ℝ → ℝ} {T c : ℝ} {k : ℕ} (hk : 0 < k) (hT : 0 ≤ T)
    (hc : 0 < c) (hs : ContinuousOn S (Icc 0 T)) (hd : StrictAntiOn S (Icc 0 T))
    (hder : ∀ t ∈ Ioo 0 T, deriv S t ≤ -c*t^(k+1)) :
    ∃ m : ℝ → ℝ, (∀ s, m s ∈ Icc 1 (1+T^k)) ∧ (∀ t ∈ Icc 0 T, m (S t) = 1+t^k) ∧
      (∀ s, S 0 ≤ s → m s = 1) ∧
      ∀ s u, |m s-m u| ≤ (((k:ℝ)+2)/c)^((k:ℝ)/(k+2)) * |s-u|^((k:ℝ)/(k+2)) := by
  obtain ⟨r, hr, he, hz, hl⟩ := inverse hT hs hd
  let a := c/((k:ℝ)+2)
  have ha : 0 < a := by unfold a; positivity
  have hm : AntitoneOn (fun t => S t + a*t^(k+2)) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hs.add (by fun_prop))
      (f' := fun t => deriv S t + a*(((k+2:ℕ):ℝ)*t^(k+1)*1))
    · rw [interior_Icc]
      intro t ht
      have hn : deriv S t < 0 := (hder t ht).trans_lt
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (pow_pos ht.1 _))
      have h := (differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt
      exact (h.add (((hasDerivAt_id' t).pow (k+2)).const_mul a)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have eq : a*(((k+2:ℕ):ℝ)*t^(k+1)*1) = c*t^(k+1) := by
        unfold a; push_cast; field_simp
      rw [eq]
      linarith [hder t ht]
  refine ⟨fun s => 1+(r s)^k, fun s => ⟨le_add_of_nonneg_right (pow_nonneg (hr s).1 _),
    add_le_add le_rfl (pow_le_pow_left₀ (hr s).1 (hr s).2 k)⟩, ?_, ?_, ?_⟩
  · intro t ht; change 1+r (S t)^k=1+t^k; rw [he t ht]
  · intro s h; simp [hz s h,zero_pow hk.ne']
  · have aux (s u : ℝ) (h : r u ≤ r s) :
        |(1+(r s)^k)-(1+(r u)^k)| ≤ (((k:ℝ)+2)/c)^((k:ℝ)/(k+2)) * |s-u|^((k:ℝ)/(k+2)) := by
      have H := hm (hr u) (hr s) h
      have H' := (neg_le_abs (S (r s)-S (r u))).trans (hl s u)
      have ht : r s^(k+2)-r u^(k+2) ≤ (((k:ℝ)+2)/c)*|s-u| := by
        rw [show ((k:ℝ)+2)/c = a⁻¹ by simp [a], inv_mul_eq_div, le_div_iff₀ ha]
        dsimp at H
        linarith
      rw [add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hr u).1 h k)),
        ← Real.mul_rpow (by positivity) (abs_nonneg _)]
      exact (power_gap k (hr u).1 h).trans (Real.rpow_le_rpow
        (sub_nonneg.mpr (pow_le_pow_left₀ (hr u).1 h _)) ht (by positivity))
    intro s u
    rcases le_total (r u) (r s) with h|h
    · exact aux s u h
    · rw [abs_sub_comm, abs_sub_comm s u]
      exact aux u s h
end Departure
