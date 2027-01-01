import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas
open Set Topology TopologicalSpace Filter
namespace Mixed
def Approx {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))
theorem compact_square {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [SeparableSpace X] (f : X × X → ℝ)
    (h1 : ∀ y, Continuous (fun x => f (x,y))) (h2 : ∀ x, Continuous (fun y => f (x,y)))
    (metricFactor : ∀ (M : Set (ℕ → ℝ)), IsCompact M →
      ∀ F : X × M → ℝ, (∀ y, Continuous (fun x => F (x,y))) →
      (∀ x, Continuous (fun y => F (x,y))) → Approx F) : Approx f := by
  classical
  let p : X → ℕ → ℝ := fun y n => f (denseSeq X n,y)
  have cp : Continuous p := continuous_pi fun n => h2 _
  let q : X → range p := rangeFactorization p
  have cq : Continuous q := cp.subtype_mk _
  have sq : Function.Surjective q := by
    rintro ⟨_,y,rfl⟩
    exact ⟨y,rfl⟩
  have hq := cq.isClosedMap.isQuotientMap cq sq
  let r := Function.surjInv sq
  let F : X × range p → ℝ := fun z => f (z.1,r z.2)
  have he (x y : X) : F (x,q y) = f (x,y) := by
    have e : q (r (q y)) = q y := Function.surjInv_eq sq _
    have h : p (r (q y)) = p y := congrArg Subtype.val e
    have eq := Continuous.ext_on (denseRange_denseSeq X) (h1 (r (q y))) (h1 y)
      (by rintro _ ⟨n,rfl⟩; exact congrFun h n)
    exact congrFun eq x
  have ch (x : X) : Continuous (fun z => F (x,z)) := by
    apply hq.continuous_iff.mpr
    simpa only [Function.comp_def,he] using h2 x
  obtain ⟨g,cg,hg⟩ := metricFactor _ (isCompact_range cp) F (fun z => h1 (r z)) ch
  refine ⟨fun n z => g n (z.1,q z.2),fun n => (cg n).comp
    (continuous_fst.prodMk (cq.comp continuous_snd)),?_⟩
  rintro ⟨x,y⟩
  simpa only [he] using hg (x,q y)
end Mixed
