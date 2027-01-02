import Result
import HitConv
namespace GG
theorem gerlach_gluck_one_input (R : ReturnLimitInput) {𝕜 : Type*} [RCLike 𝕜]
    (T : C0 𝕜 →L[𝕜] C0 𝕜) (hp : Positive T) (hc : ‖T‖ ≤ 1) (hm : MeanErgodic T) :
    WeaklyAlmostPeriodic T := gerlach_gluck R first_hit T hp hc hm

theorem gerlach_gluck_real_one_input (R : ReturnLimitInput)
    (T : C0 ℝ →L[ℝ] C0 ℝ) (hp : ∀ x : C0 ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ T x i)
    (hc : ‖T‖ ≤ 1) (hm : MeanErgodic T) : WeaklyAlmostPeriodic T :=
  gerlach_gluck_real R first_hit T hp hc hm
end GG
