import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open Set MeasureTheory Filter
namespace AV
lemma power_bound {a b θ L β : ℝ} (hL : 0 < L) (hβ : β < 1)
    (sub : Icc a b ⊆ Icc (θ-2*L) (θ+2*L)) :
    IntegrableOn (fun t : ℝ => |t-θ| ^ (-β)) (Icc a b) volume ∧
    (∫ t in Icc a b, |t-θ| ^ (-β)) ≤ 2*(2*L)^(1-β)/(1-β) := by
  let f := fun x : ℝ => |x-θ| ^ (-β)
  let g := fun x : ℝ => x ^ (-β)
  have hb : -1 < -β := by linarith
  have h : IntervalIntegrable g volume 0 (2*L) := intervalIntegral.intervalIntegrable_rpow' hb
  have l : θ-2*L ≤ θ := by linarith
  have r : θ ≤ θ+2*L := by linarith
  have e1 : EqOn f (fun t => g (θ-t)) (uIcc (θ-2*L) θ) := by
    rw [uIcc_of_le l]
    intro t ht
    dsimp [f,g]
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have e2 : EqOn f (fun t => g (t-θ)) (uIcc θ (θ+2*L)) := by
    rw [uIcc_of_le r]
    intro t ht
    dsimp [f,g]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have left : IntervalIntegrable f volume (θ-2*L) θ := by
    have q : IntervalIntegrable (fun t => g (θ-t)) volume (θ-2*L) θ := by
      simpa using (h.comp_sub_left θ).symm
    exact q.congr_uIoo (e1.symm.mono uIoo_subset_uIcc_self)
  have right : IntervalIntegrable f volume θ (θ+2*L) := by
    have q : IntervalIntegrable (fun t => g (t-θ)) volume θ (θ+2*L) := by
      simpa [add_comm] using h.comp_sub_right θ
    exact q.congr_uIoo (e2.symm.mono uIoo_subset_uIcc_self)
  have big : IntegrableOn f (Icc (θ-2*L) (θ+2*L)) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (l.trans r)).mp (left.trans right)
  refine ⟨big.mono_set sub,?_⟩
  have hpos : ∀ t, 0 ≤ f t := fun t => Real.rpow_nonneg (abs_nonneg _) _
  refine (setIntegral_mono_set big (Eventually.of_forall hpos) (Eventually.of_forall sub)).trans ?_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (l.trans r),
    ← intervalIntegral.integral_add_adjacent_intervals left right,
    intervalIntegral.integral_congr e1,intervalIntegral.integral_congr e2,
    intervalIntegral.integral_comp_sub_left g,intervalIntegral.integral_comp_sub_right g,
    sub_self,sub_sub_cancel,add_sub_cancel_left]
  dsimp [g]
  rw [integral_rpow (Or.inl hb),Real.zero_rpow (by linarith : -β+1≠0),
    show -β+1=1-β by ring]
  exact le_of_eq (by ring)
end AV
