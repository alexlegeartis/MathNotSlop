import HilbertTarget
import Mathlib.Topology.Instances.Matrix
namespace BBN
open Set Matrix
open scoped RealInnerProductSpace

theorem continuous_volume {d : Nat} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (volume : (Fin (d+1)→E)→ℝ) := by
  unfold volume rawVolume
  apply Continuous.div_const
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  have H (i : Fin d) : Continuous (fun p : Fin (d+1)→E=>edges p i) :=
    (continuous_apply i.succ).sub (continuous_apply 0)
  exact (H i).inner (H j)

variable {Y : Type*} [MetricSpace Y]

theorem continuous_volume_comp (d : Nat) (s : Fin (d+1)→Y) :
    Continuous (fun f : Y→ED d=>volume (f ∘ s)) := by
  apply continuous_volume.comp
  exact continuous_pi (fun i=>continuous_apply (s i))

def normalizedContracts (d : Nat) (y0 : Y) : Set (Y→ED d) :=
    {f | Contract f ∧ f y0=0}

theorem normalized_closed (d : Nat) (y0 : Y) : IsClosed (normalizedContracts d y0) := by
  have H : {f : Y→ED d | Contract f} = ⋂ x : Y, ⋂ y : Y, {f | dist (f x) (f y)≤dist x y} := by
    ext f
    simp [Contract]
  have hc : IsClosed {f : Y→ED d | Contract f} := by
    rw [H]
    exact isClosed_iInter (fun x=>isClosed_iInter (fun y=>isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const))
  exact hc.inter (isClosed_eq (continuous_apply y0) continuous_const)

theorem normalized_compact (d : Nat) (y0 : Y) : IsCompact (normalizedContracts d y0) := by
  let K : Set (Y→ED d) := Set.pi Set.univ (fun y=>Metric.closedBall (0:ED d) (dist y y0))
  have hK : IsCompact K := isCompact_univ_pi (fun _=>isCompact_closedBall _ _)
  apply hK.of_isClosed_subset (normalized_closed d y0)
  intro f hf
  change f∈Set.pi Set.univ _
  intro y hy
  exact by simpa [Metric.mem_closedBall,hf.2] using hf.1 y y0

theorem normalize_contract (d : Nat) (y0 : Y) (f : Y→ED d) (hf : Contract f) :
    (fun y=>f y-f y0)∈normalizedContracts d y0 := by
  refine ⟨?_,by simp⟩
  intro x y
  rw [dist_eq_norm]
  rw [show f x-f y0-(f y-f y0)=f x-f y by abel]
  simpa [dist_eq_norm] using hf x y

theorem AV_attained (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    ∃ f : Y→ED d, Contract f ∧ volume (f ∘ s)=AV d s := by
  let y0 := s 0
  have hnonempty : (normalizedContracts d y0).Nonempty :=
    ⟨fun _=>0,contract_const _,rfl⟩
  obtain ⟨f,hf,hmax⟩ := (normalized_compact d y0).exists_isMaxOn hnonempty (continuous_volume_comp d s).continuousOn
  refine ⟨f,hf.1,le_antisymm (volume_le_AV d hd s f hf.1) ?_⟩
  apply AV_le
  intro g hg
  have H := hmax (normalize_contract d y0 g hg)
  change volume (fun i=>g (s i)-g y0)≤volume (f ∘ s) at H
  rw [show (fun i=>g (s i)-g y0)=fun i=>(g ∘ s) i-g y0 by rfl,volume_translate] at H
  exact H

theorem L2AV_maximum (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    ∃ f : Y→L2, Contract f ∧ volume (f ∘ s)=L2AV d s ∧
      ∀ g : Y→L2, Contract g → volume (g ∘ s)≤volume (f ∘ s) := by
  obtain ⟨f,hf,he⟩ := AV_attained d hd s
  let A := finiteToL2 (ED d)
  let g : Y→L2 := A ∘ f
  have hg : Contract g := fun x y=>by simpa [g,A.isometry.dist_eq] using hf x y
  have hge : volume (g ∘ s)=L2AV d s := by
    rw [L2AV_eq d hd,←he]
    exact volume_linearIsometry A (f ∘ s)
  refine ⟨g,hg,hge,?_⟩
  intro q hq
  rw [hge,L2AV_eq d hd]
  exact arbitrary_volume_le_AV d hd s q hq

#print axioms AV_attained
#print axioms L2AV_maximum
end BBN
