import Base
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Order.Filter.Ultrafilter.Basic
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

theorem ultra_coords (f : ℕ → C0 𝕜) (u : Ultrafilter ℕ) {B : ℝ} (hb : ∀ n, ‖f n‖ ≤ B) :
    ∃ w : ℕ → 𝕜, ∀ i, Tendsto (fun n => f n i) (u : Filter ℕ) (𝓝 (w i)) := by
  haveI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have H (i : ℕ) : ∃ c : 𝕜, Tendsto (fun n => f n i) (u : Filter ℕ) (𝓝 c) := by
    let v := u.map (fun n => f n i)
    have hv : ↑v ≤ 𝓟 (Metric.closedBall (0:𝕜) B) := by
      apply le_principal_iff.mpr
      change {n | f n i ∈ Metric.closedBall (0:𝕜) B} ∈ (u : Filter ℕ)
      exact Eventually.of_forall fun n => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (coord_le (f n) i).trans (hb n)
    obtain ⟨c,_,hc⟩ := (isCompact_closedBall (0:𝕜) B).ultrafilter_le_nhds v hv
    exact ⟨c,hc⟩
  choose w hw using H
  exact ⟨w,hw⟩

theorem ultra_dominated (f : ℕ → C0 𝕜) (u : Ultrafilter ℕ) {B : ℝ}
    (hb : ∀ n, ‖f n‖ ≤ B) (h : C0 𝕜) (hd : ∀ n i, ‖f n i‖ ≤ ‖h i‖) :
    ∃ y : C0 𝕜, ∀ i, Tendsto (fun n => f n i) (u : Filter ℕ) (𝓝 (y i)) := by
  obtain ⟨w,hw⟩ := ultra_coords f u hb
  have H (i : ℕ) : ‖w i‖ ≤ ‖h i‖ :=
    le_of_tendsto ((hw i).norm) (Eventually.of_forall fun n => hd n i)
  have hz : Tendsto w atTop (𝓝 0) := squeeze_zero_norm H (by simpa using (null h).norm)
  exact ⟨ofSeq w hz,hw⟩

theorem ultra_of_null (f : ℕ → C0 𝕜) (u : Ultrafilter ℕ)
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0)) :
    ∃ y : C0 𝕜, ∀ i, Tendsto (fun n => f n i) (u : Filter ℕ) (𝓝 (y i)) := by
  rcases u.le_cofinite_or_eq_pure with hu | ⟨n,rfl⟩
  · rw [Nat.cofinite_eq_atTop] at hu
    exact ⟨0,fun i => (h i).mono_left hu⟩
  · exact ⟨f n,fun i => by simp [tendsto_pure_nhds]⟩

end GG
