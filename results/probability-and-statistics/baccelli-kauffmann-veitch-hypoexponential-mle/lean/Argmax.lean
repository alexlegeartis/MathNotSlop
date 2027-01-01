import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open Filter Set Topology
namespace BKV
variable {X : Type*} [TopologicalSpace X] {K : Set X} {x : X}
    {F : ℕ → X → ℝ} {f : X → ℝ}

lemma argmax_open (hK : IsCompact K) (hx : x ∈ K) (hf : ContinuousOn f K)
    (hu : ∀ y ∈ K, y ≠ x → f y < f x)
    (ht : TendstoUniformlyOn F f atTop K) {U : Set X} (ho : IsOpen U) (hu' : x ∈ U) :
    ∀ᶠ n in atTop, ∀ y ∈ K, F n x ≤ F n y → y ∈ U := by
  by_cases hn : (K \ U).Nonempty
  · obtain ⟨z,hz,hm⟩ := (hK.diff ho).exists_isMaxOn hn
      (hf.mono (show K \ U ⊆ K from fun _ h => h.1))
    have hg := hu z hz.1 (fun e => hz.2 (e.symm ▸ hu'))
    have hp : 0 < (f x-f z)/3 := by linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ hp] with n H y hy hxy
    by_contra hb
    have hzy : f y ≤ f z := hm (show y ∈ K \ U from ⟨hy,hb⟩)
    have h1 := H x hx
    have h2 := H y hy
    rw [Real.dist_eq,abs_lt] at h1 h2
    linarith
  · exact Eventually.of_forall fun _ y hy _ => by
      by_contra h
      exact hn ⟨y,hy,h⟩

lemma argmax_all (hK : IsCompact K) (hx : x ∈ K) (hf : ContinuousOn f K)
    (hu : ∀ y ∈ K, y ≠ x → f y < f x)
    (ht : TendstoUniformlyOn F f atTop K) (hF : ∀ᶠ n in atTop, ContinuousOn (F n) K)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, (∃ y ∈ K, IsMaxOn (F n) K y) ∧
      ∀ y ∈ K, IsMaxOn (F n) K y → y ∈ U := by
  obtain ⟨V,hsub,hop,hm⟩ := mem_nhds_iff.mp hU
  filter_upwards [hF,argmax_open hK hx hf hu ht hop hm] with n hc H
  exact ⟨hK.exists_isMaxOn ⟨x,hx⟩ hc,fun y hy ha => hsub (H y hy (ha hx))⟩
end BKV
