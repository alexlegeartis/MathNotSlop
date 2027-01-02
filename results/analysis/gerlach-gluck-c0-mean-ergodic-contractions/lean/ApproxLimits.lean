import CoordLimits
import PosPower
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

theorem ultra_all {T : C0 𝕜 →L[𝕜] C0 𝕜} (hc : ‖T‖ ≤ 1) (u : Ultrafilter ℕ)
    (h : ∀ j, ∃ y : C0 𝕜, ∀ i, Tendsto (fun n => ((T^n) (e 𝕜 j)) i)
      (u : Filter ℕ) (𝓝 (y i))) (x : C0 𝕜) :
    ∃ y : C0 𝕜, ∀ i, Tendsto (fun n => ((T^n) x) i) (u : Filter ℕ) (𝓝 (y i)) := by
  obtain ⟨w,hw⟩ := ultra_coords (fun n => (T^n) x) u (pow_bound hc x)
  choose Y hY using h
  let z (N : ℕ) : C0 𝕜 := ∑ j ∈ range N, x j • Y j
  have hz (N i : ℕ) : Tendsto (fun n => ((T^n) (trunc x N)) i) (u : Filter ℕ) (𝓝 (z N i)) := by
    have H := tendsto_finsetSum (range N) fun j _ => (hY j i).const_mul (x j)
    have E (n : ℕ) : ((T^n) (trunc x N)) i =
        ∑ j ∈ range N, x j * ((T^n) (e 𝕜 j)) i := by
      change ev i ((T^n) (trunc x N)) = _
      simp [trunc,map_sum,map_smul,smul_eq_mul]
    have F : z N i = ∑ j ∈ range N, x j * Y j i := by
      change ev i (z N) = _
      simp [z,map_sum,map_smul,smul_eq_mul]
    rw [F]
    exact H.congr' (Eventually.of_forall fun n => (E n).symm)
  have he (N i : ℕ) : ‖w i - z N i‖ ≤ ‖x - trunc x N‖ := by
    apply le_of_tendsto ((hw i).sub (hz N i)).norm
    exact Eventually.of_forall fun n => by
      have H := (coord_le ((T^n) (x - trunc x N)) i).trans (pow_bound hc _ n)
      simpa only [map_sub,ZeroAtInftyContinuousMap.sub_apply] using H
  have wnull : Tendsto w atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨N,hN⟩ := (Metric.tendsto_nhds.mp (trunc_limit x) (r/2) (by positivity)).exists
    have hN' : ‖x - trunc x N‖ < r/2 := by simpa [dist_eq_norm,norm_sub_rev] using hN
    filter_upwards [Metric.tendsto_nhds.mp (null (z N)) (r/2) (by positivity)] with i hi
    rw [dist_zero_right] at hi ⊢
    calc
      ‖w i‖ ≤ ‖w i - z N i‖ + ‖z N i‖ := by simpa using norm_sub_le (w i - z N i) (-z N i)
      _ < r := by linarith [he N i]
  exact ⟨ofSeq w wnull,hw⟩

end GG
