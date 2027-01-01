import Spectral
noncomputable section
open scoped lp ENNReal Topology
open Filter Set TopologicalSpace Finset
namespace Barnes

def finiteApprox (s:Finset ℕ) (x:ℕ→ℂ):L1:=∑ i∈s, lp.single 1 i (x i)
def finiteSupportSet : Set L1 := ⋃ s:Finset ℕ, Set.range (finiteApprox s)

lemma finiteApprox_cont (s:Finset ℕ):Continuous (finiteApprox s):=by
  unfold finiteApprox
  apply continuous_finset_sum
  intro i hi
  exact (lp.singleContinuousLinearMap ℂ (fun _ : ℕ=>ℂ) 1 i).continuous.comp (continuous_apply i)

lemma finiteSupport_separable : IsSeparable finiteSupportSet :=by
  unfold finiteSupportSet
  exact IsSeparable.iUnion (fun s=>isSeparable_range (finiteApprox_cont s))

lemma finiteSupport_dense : Dense finiteSupportSet:=by
  intro x
  have H:=lp.hasSum_single (p:=1) (by norm_num : (1:ENNReal)≠⊤) x
  change Tendsto (fun s:Finset ℕ=>∑ i∈s,lp.single 1 i (x i)) atTop (𝓝 x) at H
  apply isClosed_closure.mem_of_tendsto H
  apply Eventually.of_forall
  intro s
  apply subset_closure
  exact mem_iUnion.mpr ⟨s,⟨fun i=>x i,rfl⟩⟩

theorem l1_separable : L1Separable:=
  finiteSupport_dense.isSeparable_iff.mp finiteSupport_separable

end Barnes
