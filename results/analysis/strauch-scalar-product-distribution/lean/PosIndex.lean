import Flat

open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def PosVector (s : ℕ) := {k : Fin s→ℕ // ∀ i, 0 < k i}
def posEquiv (s : ℕ) : (Fin s→ℕ) ≃ PosVector s where
  toFun a := ⟨fun i => a i+1, fun _ => Nat.succ_pos _⟩
  invFun k := fun i => k.1 i-1
  left_inv a := by funext i; simp
  right_inv k := by
    apply Subtype.ext
    funext i
    change k.1 i - 1 + 1 = k.1 i
    have := k.2 i
    omega

def positiveTerm {s : ℕ} (k : PosVector s) (x : ℝ) :=
  spline k.1 x / ∏ i, (k.1 i:ℝ)

theorem positive_series (P : DirichletIntegral) (s : ℕ) (hs : 0 < s) (x : ℝ) :
    HasSum (fun k : PosVector s => positiveTerm k x) (g s x) := by
  apply (posEquiv s).hasSum_iff.mp
  have heq : (fun a : Fin s→ℕ => positiveTerm (posEquiv s a) x) =
      fun a => splTerm a x := by
    funext a
    change spline (fun i => a i+1) x / ∏ i, ((a i+1:ℕ):ℝ) = _
    simp [splTerm]
  change HasSum (fun a : Fin s→ℕ => positiveTerm (posEquiv s a) x) _
  rw [heq]
  exact series_hasSum P hs x

theorem H2_at_one (D : DilogSpecialValue) : H 2 1 = -π^2/6 := by
  have h1 : Tendsto (fun y : ℝ => H 2 (1+y)) (𝓝[>] 0) (𝓝 (H 2 1)) := by
    have hc : ContinuousAt (fun y : ℝ => H 2 (1+y)) 0 := by
      have hi : ContinuousAt (fun y : ℝ => 1+y) 0 := (continuous_const.add continuous_id).continuousAt
      have hh : ContinuousAt (H 2) ((fun y : ℝ => 1+y) 0) := by
        simpa using H_cont_pos 1 1 (by norm_num)
      exact hh.comp hi
    simpa using hc.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h2 : Tendsto (fun y : ℝ => -π^2/6 - 2*log y*log (1+y) - 2*Dactual y)
      (𝓝[>] 0) (𝓝 (-π^2/6)) := by
    have hD : Tendsto Dactual (𝓝[>] 0) (𝓝 0) := by
      simpa [Dactual_zero] using Dactual_cont.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hlog := logpair_zero.const_mul (2:ℝ)
    have ht := ((tendsto_const_nhds (x := (-π^2/6:ℝ))).sub hlog).sub (hD.const_mul 2)
    have heq : (fun y : ℝ => -π^2/6 - 2*log y*log (1+y) - 2*Dactual y) =
        (fun y : ℝ => -π^2/6 - 2*(log y*log (1+y)) - 2*Dactual y) := by
      funext y; ring
    rw [heq]
    have heq2 : (-π^2/6:ℝ) = -π^2/6-2*0-2*0 := by ring
    rw [←heq2] at ht
    exact ht
  have heq : (fun y : ℝ => H 2 (1+y)) =ᶠ[𝓝[>] 0]
      (fun y : ℝ => -π^2/6 - 2*log y*log (1+y) - 2*Dactual y) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with y hy hy1
    exact H2_original Dactual (Dactual_facts D) y hy (show y ≤ 1 from hy1.le)
  exact tendsto_nhds_unique h1 (h2.congr' heq.symm)

end
end Strauch
