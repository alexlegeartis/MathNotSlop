import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas
open Set Topology TopologicalSpace Filter
namespace Mixed
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [CompactSpace X]
theorem countable_pair [Nonempty E] (f : X × E → ℝ)
    (hsep : ∀ x y, (∀ e, f (x,e) = f (y,e)) → x = y)
    (hc : ∀ T : C(E,C(X,ℝ)), SeparableSpace (range T))
    (g : ℕ → X × E → ℝ) (hg : ∀ n, Continuous (g n))
    (ht : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    SecondCountableTopology X := by
  let T : ℕ → C(E,C(X,ℝ)) := fun n =>
    (show C(E × X,ℝ) from ⟨fun z => g n (z.2,z.1), (hg n).comp continuous_swap⟩).curry
  letI : ∀ n, SeparableSpace (range (T n)) := fun n => hc (T n)
  letI : ∀ n, Nonempty (range (T n)) := fun n => (range_nonempty (T n)).to_subtype
  let d := fun n => denseSeq (range (T n))
  let q : X → ℕ × ℕ → ℝ := fun x p => (d p.1 p.2).val x
  have cq : Continuous q := continuous_pi fun p => (d p.1 p.2).val.continuous
  have iq : Function.Injective q := by
    intro x y e
    apply hsep
    intro a
    have ee (n : ℕ) : g n (x,a) = g n (y,a) := by
      have cc (z : X) : Continuous (fun b : range (T n) => b.val z) :=
        (continuous_eval_const z).comp continuous_subtype_val
      have h : (fun b : range (T n) => b.val x) = (fun b : range (T n) => b.val y) := by
        refine Continuous.ext_on (denseRange_denseSeq (range (T n))) (cc x) (cc y) ?_
        rintro _ ⟨k,rfl⟩
        exact congrFun e (n,k)
      exact congrFun h ⟨T n a,a,rfl⟩
    exact tendsto_nhds_unique ((ht (x,a)).congr ee) (ht (y,a))
  exact (cq.isClosedEmbedding iq).isEmbedding.secondCountableTopology
end Mixed
