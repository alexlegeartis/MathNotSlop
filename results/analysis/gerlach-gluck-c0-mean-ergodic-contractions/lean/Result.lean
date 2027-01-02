import Markov
import ApproxLimits
import Weak
import Ultra
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

def WeaklyAlmostPeriodic (T : C0 𝕜 →L[𝕜] C0 𝕜) : Prop :=
  ∀ x : C0 𝕜, IsCompact (closure (range (fun n : ℕ => toWeakSpace 𝕜 (C0 𝕜) ((T^n) x))))

theorem basis_ultra (R : ReturnLimitInput) (F : FirstHitInput)
    {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (hc : ‖T‖ ≤ 1) (hm : MeanErgodic T)
    (j : ℕ) (u : Ultrafilter ℕ) :
    ∃ y : C0 𝕜, ∀ i, Tendsto (fun n => ((T^n) (e 𝕜 j)) i)
      (u : Filter ℕ) (𝓝 (y i)) := by
  obtain ⟨h,hh⟩ := hm (e 𝕜 j)
  have hpos := mean_pos hp hh
  by_cases hj : 0 < RCLike.re (h j)
  · have hfix := mean_fixed (pow_bound hc (e 𝕜 j)) hh
    obtain ⟨H,hH⟩ := mean_majorant hp hpos hfix hj
    exact ultra_dominated (fun n => (T^n) (e 𝕜 j)) u (pow_bound hc _) H hH
  · have he : RCLike.re (h j) = 0 := le_antisymm (le_of_not_gt hj) (hpos j).1
    have H := mean_coord hp hh j
    rw [he] at H
    exact ultra_of_null (fun n => (T^n) (e 𝕜 j)) u (column_decay R F hp hc H)

theorem gerlach_gluck (R : ReturnLimitInput) (F : FirstHitInput)
    (T : C0 𝕜 →L[𝕜] C0 𝕜) (hp : Positive T) (hc : ‖T‖ ≤ 1)
    (hm : MeanErgodic T) : WeaklyAlmostPeriodic T := by
  intro x
  apply compact_of_ultra
  intro u
  obtain ⟨y,hy⟩ := ultra_all hc u (fun j => basis_ultra R F hp hc hm j u) x
  refine ⟨toWeakSpace 𝕜 (C0 𝕜) y, ?_⟩
  exact weak_of_coords (fun n => (T^n) x) y (Eventually.of_forall (pow_bound hc x)) hy

theorem real_positive_iff (T : C0 ℝ →L[ℝ] C0 ℝ) :
    Positive T ↔ ∀ x : C0 ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ T x i := by
  constructor
  · intro h x hx i
    exact (h x (fun k => ⟨hx k,rfl⟩) i).1
  · intro h x hx i
    exact ⟨h x (fun k => (hx k).1) i,rfl⟩

theorem gerlach_gluck_real (R : ReturnLimitInput) (F : FirstHitInput)
    (T : C0 ℝ →L[ℝ] C0 ℝ) (hp : ∀ x : C0 ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ T x i)
    (hc : ‖T‖ ≤ 1) (hm : MeanErgodic T) : WeaklyAlmostPeriodic T :=
  gerlach_gluck R F T ((real_positive_iff T).mpr hp) hc hm

end GG
